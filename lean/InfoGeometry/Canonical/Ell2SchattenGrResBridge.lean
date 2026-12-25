/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Analysis.HilbertSpaceSchattenIdeals
import InfoGeometry.Analysis.FredholmDeterminantTraceClass
import InfoGeometry.Canonical.AlgebraicSchattenSchwingerCocycle
import InfoGeometry.Canonical.PressleySegalCocycleBridge
import InfoGeometry.Canonical.RestrictedGroupCentralExtension
import InfoGeometry.OperatorAlgebra.RestrictedGlCentralExtension
import InfoGeometry.Canonical.BilateralShiftSchwingerWitness
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity

/-!
# Genuine `ℓ²(ℤ)` Schatten Ideals and Segal–Wilson `Gr_res` Central Extension Bridge

This module connects the concrete Hilbert–Schmidt (`S₂`) and trace-class (`S₁`) operator
ideals and infinite-dimensional Fredholm determinant `fredholmDet` to the abstract cocycle and
central-extension frameworks:

1. **Full `TraceIdealPair` and `SchattenIdealPair` Instantiations:**
   - For any complex Hilbert space `H`, `hilbertTraceIdealPair` and `hilbertSchattenIdealPair` on
     `(H →L[ℂ] H)`, proving exact agreement of `schwingerCocycleH`, `omegaPS`, `psCocycle`, and
     `hilbertSchattenPeirceData.schwingerCocycle`.
   - On `ℓ²(ℤ, ℂ)`'s restricted operator algebra `HResAlg`, `hresTraceIdealPair` and
     `hresSchattenIdealPair`, proving exact agreement of `ell2IntSchattenPeirceData.schwingerCocycle`,
     `omegaPS`, and `psCocycle`.
2. **Genuine Segal–Wilson `RelDetSystem I ℂˣ`, `GLResCentralExt`, and `URes`:**
   - `hilbertRelDetSystem` and `hresRelDetSystem` constructed via `fredholmDet` (`Units.mk0` from
     `fredholmDet_ne_zero_iff_isUnit`, multiplicativity from `fredholmDet_mul`, conjugation
     invariance from `fredholmDet_sylvester`, and Sylvester swap from `fredholmDet_sylvester_hs`).
   - Concrete `Ell2GLRes`, `Ell2GLResZero`, `Ell2URes`, `Ell2GLResCentralExt` (and their
     `HResAlg` counterparts) with genuine non-trivial shift inhabitants.
3. **Kac–Moody / Heisenberg Law and Non-Splitting Theorem:**
   - Exact Kac–Moody cocycle law `ω_PS(U^m, U^n) = m * δ_{m+n, 0}` on all bilateral shift powers
     `shiftPow m` (`m, n ∈ ℤ`) and three-line nontriviality witness on `(U, U⁻¹)`.
   - Concrete group-level non-splitting witness `ell2GLResCentralExt_not_split` constructed from
     the commuting pair `1 + (1/4) U` and `1 + (1/4) U⋆` in `Ell2GLResZero`, whose big-cell lifts
     have non-trivial central commutator `[s(g₁), s(g₂)] ≠ 1` in `Ell2GLResCentralExt`.
-/

namespace InfoGeometry.Canonical.Ell2SchattenGrResBridge

open scoped ComplexOrder ComplexConjugate InnerProductSpace ENNReal
open Complex
open InfoGeometry.Analysis.HilbertSpaceSchattenIdeals
open InfoGeometry.Analysis.FredholmDeterminantTraceClass
open InfoGeometry.Canonical.AlgebraicSchattenSchwingerCocycle
open InfoGeometry.Canonical.PressleySegalCocycleBridge
open InfoGeometry.Canonical.RestrictedGroupCentralExtension
open InfoGeometry.OperatorAlgebra.RestrictedGlCentralExtension
open InfoGeometry.Algebraic.NoncommMoritaPeirce

section HilbertIdealPairs

variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Concrete `PressleySegalCocycleBridge.TraceIdealPair` on `(H →L[ℂ] H)` using
`(hilbertSchmidtIdeal H, traceClassIdeal H)` and `traceClassOpTrace`. -/
noncomputable def hilbertTraceIdealPair : TraceIdealPair (H →L[ℂ] H) ℂ where
  I_HS := hilbertSchmidtIdeal H
  hs_mul_left A {_} hT := isHilbertSchmidt_mul_left A hT
  hs_mul_right {_} A hT := isHilbertSchmidt_mul_right A hT
  I_TC := traceClassIdeal H
  tc_mul_left A {_} hK := mul_left_mem_traceClassIdeal A hK
  tc_mul_right {_} A hK := mul_right_mem_traceClassIdeal A hK
  mul_hs_mem_tc hU hV := hilbertSchmidt_mul_mem_traceClass hU hV
  tr := traceClassOpTrace
  tr_cyclic_hs hU hV := opTrace_mul_comm_hilbertSchmidt hU hV
  tr_cyclic_left A {_} hK := opTrace_mul_comm_traceClass A hK

/-- Concrete `RestrictedGlCentralExtension.SchattenIdealPair` on `(H →L[ℂ] H)` using
`(hilbertSchmidtIdeal H, traceClassIdeal H)` and `opTrace`. -/
noncomputable def hilbertSchattenIdealPair : SchattenIdealPair (H →L[ℂ] H) ℂ where
  InHS x := x ∈ hilbertSchmidtIdeal H
  InTC x := x ∈ traceClassIdeal H
  zero_HS := (hilbertSchmidtIdeal H).zero_mem
  add_HS := (hilbertSchmidtIdeal H).add_mem
  neg_HS := (hilbertSchmidtIdeal H).neg_mem
  mul_left_HS A {_} hT := isHilbertSchmidt_mul_left A hT
  mul_right_HS {_} A hT := isHilbertSchmidt_mul_right A hT
  zero_TC := (traceClassIdeal H).zero_mem
  add_TC := (traceClassIdeal H).add_mem
  neg_TC := (traceClassIdeal H).neg_mem
  mul_left_TC A {_} hK := mul_left_mem_traceClassIdeal A hK
  mul_right_TC {_} A hK := mul_right_mem_traceClassIdeal A hK
  mul_HS_mem_TC hU hV := hilbertSchmidt_mul_mem_traceClass hU hV
  tr := opTrace
  tr_add h1 h2 := opTrace_add h1 h2
  tr_neg _ := opTrace_neg _
  tr_cyclic_HS hU hV := opTrace_mul_comm_hilbertSchmidt hU hV
  tr_cyclic_TC A {_} hK := opTrace_mul_comm_traceClass A hK

variable {H}

theorem hilbert_inGlRes_iff (P x : H →L[ℂ] H) (hP : P * P = P) :
    InGlRes (hilbertSchattenIdealPair H) P x ↔ inHilbertGRes P x := by
  have h1 : P * x - x * P =
      cartanS P * InfoGeometry.OperatorAlgebra.RestrictedGlCentralExtension.peirceOdd P x :=
    lieBracket_proj_eq_cartanS_mul_peirceOdd hP x
  have h2 : InfoGeometry.OperatorAlgebra.RestrictedGlCentralExtension.peirceOdd P x =
      cartanS P * (P * x - x * P) := by
    rw [h1, ← mul_assoc,
      InfoGeometry.OperatorAlgebra.RestrictedGlCentralExtension.cartanS_sq hP, one_mul]
  constructor
  · intro hx
    change P * x - x * P ∈ hilbertSchmidtIdeal H
    rw [h1]
    exact isHilbertSchmidt_mul_left _ hx
  · intro hx
    change InfoGeometry.OperatorAlgebra.RestrictedGlCentralExtension.peirceOdd P x ∈
      hilbertSchmidtIdeal H
    rw [h2]
    exact isHilbertSchmidt_mul_left _ hx

theorem hilbert_omegaPS_eq_schwingerCocycleH (P : H →L[ℂ] H) (hP : P * P = P)
    {x y : H →L[ℂ] H} (hx : inHilbertGRes P x) (hy : inHilbertGRes P y) :
    omegaPS (hilbertSchattenIdealPair H) P x y = schwingerCocycleH P x y := by
  have hx' := (hilbert_inGlRes_iff P x hP).mpr hx
  have hy' := (hilbert_inGlRes_iff P y hP).mpr hy
  exact omegaPS_eq_cornerDefect_sub (hilbertSchattenIdealPair H) hP hx' hy'

theorem hilbert_psCocycle_eq_omegaPS (P : H →L[ℂ] H)
    (X Y : PressleySegalCocycleBridge.GlRes P (hilbertTraceIdealPair H)) :
    psCocycle P (hilbertTraceIdealPair H) X Y =
      omegaPS (hilbertSchattenIdealPair H) P X.1 Y.1 := by
  rfl

theorem hilbert_schwingerCocycle_eq_omegaPS (P : H →L[ℂ] H) (hP : P * P = P)
    {x y : H →L[ℂ] H} (hx : inHilbertGRes P x) (hy : inHilbertGRes P y) :
    (hilbertSchattenPeirceData P hP).schwingerCocycle x y =
      omegaPS (hilbertSchattenIdealPair H) P x y := by
  rw [hilbertSchattenPeirceData_schwingerCocycle_eq P hP hx hy,
    hilbert_omegaPS_eq_schwingerCocycleH P hP hx hy]

end HilbertIdealPairs

section HResIdealPairs

/-- Concrete `PressleySegalCocycleBridge.TraceIdealPair` on `HResAlg` induced by
`ell2IntSchattenPeirceData`. -/
noncomputable def hresTraceIdealPair : TraceIdealPair HResAlg ℂ :=
  traceIdealPairOfSchattenPeirceData ell2IntSchattenPeirceData
    (fun {_ _} hu hv => renormTrace_mul_comm_hresI2 hu hv)

/-- Concrete `RestrictedGlCentralExtension.SchattenIdealPair` on `HResAlg` induced by
`ell2IntSchattenPeirceData`. -/
noncomputable def hresSchattenIdealPair : SchattenIdealPair HResAlg ℂ :=
  schattenIdealPairOfSchattenPeirceData ell2IntSchattenPeirceData
    (fun {_ _} hu hv => renormTrace_mul_comm_hresI2 hu hv)

theorem hres_inGlRes_iff (x : HResAlg) :
    InGlRes hresSchattenIdealPair hardyInHRes x ↔ ell2IntSchattenPeirceData.inGRes x :=
  inGlRes_iff_inGRes ell2IntSchattenPeirceData
    (fun {_ _} hu hv => renormTrace_mul_comm_hresI2 hu hv) x

theorem ell2Int_omegaPS_eq_schwingerCocycle {x y : HResAlg}
    (hx : ell2IntSchattenPeirceData.inGRes x) (hy : ell2IntSchattenPeirceData.inGRes y) :
    omegaPS hresSchattenIdealPair hardyInHRes x y =
      ell2IntSchattenPeirceData.schwingerCocycle x y :=
  omegaPS_eq_schwingerCocycle ell2IntSchattenPeirceData
    (fun {_ _} hu hv => renormTrace_mul_comm_hresI2 hu hv) hx hy

theorem ell2Int_psCocycle_eq_schwingerCocycle
    (X Y : PressleySegalCocycleBridge.GlRes hardyInHRes hresTraceIdealPair) :
    psCocycle hardyInHRes hresTraceIdealPair X Y =
      ell2IntSchattenPeirceData.schwingerCocycle X.1 Y.1 :=
  psCocycle_eq_schwingerCocycle ell2IntSchattenPeirceData
    (fun {_ _} hu hv => renormTrace_mul_comm_hresI2 hu hv) X Y

theorem ell2Int_psCocycle_eq_omegaPS
    (X Y : PressleySegalCocycleBridge.GlRes hardyInHRes hresTraceIdealPair) :
    psCocycle hardyInHRes hresTraceIdealPair X Y =
      omegaPS hresSchattenIdealPair hardyInHRes X.1 Y.1 := by
  have hx : ell2IntSchattenPeirceData.inGRes X.1 :=
    (inGRes_iff_peirceOdd_mem_I2 ell2IntSchattenPeirceData X.1).mpr X.2
  have hy : ell2IntSchattenPeirceData.inGRes Y.1 :=
    (inGRes_iff_peirceOdd_mem_I2 ell2IntSchattenPeirceData Y.1).mpr Y.2
  rw [ell2Int_psCocycle_eq_schwingerCocycle X Y,
    ell2Int_omegaPS_eq_schwingerCocycle hx hy]

end HResIdealPairs

section FredholmRelDetSystems

/-- Genuine infinite-dimensional `RelDetSystem` on `(H →L[ℂ] H)` with `C = ℂˣ` using
`FredholmDeterminantTraceClass.fredholmDet` (no finite-matrix or scalar proxy). -/
noncomputable def hilbertRelDetSystem (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] :
    RelDetSystem (hilbertSchattenIdealPair H) ℂˣ where
  det₁ :=
    { toFun := fun x =>
        Units.mk0
          (fredholmDet ⟨(x.1 : H →L[ℂ] H) - 1, x.2⟩)
          ((fredholmDet_ne_zero_iff_isUnit ⟨(x.1 : H →L[ℂ] H) - 1, x.2⟩).mpr (by
            have h1 : (1 : H →L[ℂ] H) + ((x.1 : H →L[ℂ] H) - 1) = (x.1 : H →L[ℂ] H) := by
              abel
            rw [h1]
            exact x.1.isUnit))
      map_one' := by
        ext
        have h0 : (⟨((1 : TCUnit (hilbertSchattenIdealPair H)).1 : H →L[ℂ] H) - 1,
            (1 : TCUnit (hilbertSchattenIdealPair H)).2⟩ : traceClassIdeal H) = 0 := by
          ext1; simp
        change fredholmDet ⟨((1 : TCUnit (hilbertSchattenIdealPair H)).1 : H →L[ℂ] H) - 1,
          (1 : TCUnit (hilbertSchattenIdealPair H)).2⟩ = 1
        rw [h0, fredholmDet_zero]
      map_mul' := fun x y => by
        ext
        change fredholmDet ⟨((x * y : TCUnit (hilbertSchattenIdealPair H)).1 : H →L[ℂ] H) - 1,
            (x * y).2⟩ =
          fredholmDet ⟨(x.1 : H →L[ℂ] H) - 1, x.2⟩ *
            fredholmDet ⟨(y.1 : H →L[ℂ] H) - 1, y.2⟩
        rw [← fredholmDet_mul]
        congr 1
        refine Subtype.ext ?_
        dsimp only
        have hxy : ((x * y : TCUnit (hilbertSchattenIdealPair H)).1 : H →L[ℂ] H) =
            (x.1 : H →L[ℂ] H) * (y.1 : H →L[ℂ] H) := rfl
        rw [hxy]
        simp only [mul_sub, sub_mul, one_mul, mul_one]
        abel }
  det₁_conj g x := by
    ext
    change fredholmDet ⟨((g * x.1 * g⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) - 1,
        (tcUnitSubgroup_normal (hilbertSchattenIdealPair H)).conj_mem x.1 x.2 g⟩ =
      fredholmDet ⟨(x.1 : H →L[ℂ] H) - 1, x.2⟩
    have hconj : ((g * x.1 * g⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) - 1 =
        (g : H →L[ℂ] H) * (((x.1 : H →L[ℂ] H) - 1) * ((g⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H)) := by
      have hR : (g : H →L[ℂ] H) * ((g⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) = 1 := g.mul_inv
      calc ((g * x.1 * g⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) - 1
          = (g : H →L[ℂ] H) * (x.1 : H →L[ℂ] H) * ((g⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) -
              (g : H →L[ℂ] H) * ((g⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) := by
                simp only [Units.val_mul, hR]
        _ = (g : H →L[ℂ] H) * (((x.1 : H →L[ℂ] H) - 1) *
              ((g⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H)) := by noncomm_ring
    let K' : traceClassIdeal H := ⟨((x.1 : H →L[ℂ] H) - 1) * ((g⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H),
      mul_right_mem_traceClassIdeal _ x.2⟩
    have hsyl := fredholmDet_sylvester (g : H →L[ℂ] H) K'
    have hL : (⟨((g * x.1 * g⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) - 1,
        (tcUnitSubgroup_normal (hilbertSchattenIdealPair H)).conj_mem x.1 x.2 g⟩ :
        traceClassIdeal H) = ⟨(g : H →L[ℂ] H) * K'.1, mul_left_mem_traceClassIdeal _ K'.2⟩ :=
      Subtype.ext hconj
    have hR : (⟨K'.1 * (g : H →L[ℂ] H), mul_right_mem_traceClassIdeal _ K'.2⟩ :
        traceClassIdeal H) = ⟨(x.1 : H →L[ℂ] H) - 1, x.2⟩ := by
      ext1
      dsimp only [K']
      rw [mul_assoc, g.inv_mul, mul_one]
    rw [hL, hsyl, hR]
  det₁_sylvester {u v} hu hv x y hx hy := by
    ext
    change fredholmDet ⟨(x.1 : H →L[ℂ] H) - 1, x.2⟩ =
      fredholmDet ⟨(y.1 : H →L[ℂ] H) - 1, y.2⟩
    have hx' : (⟨(x.1 : H →L[ℂ] H) - 1, x.2⟩ : traceClassIdeal H) =
        ⟨u * v, mul_mem_traceClassIdeal_of_hs hu hv⟩ := by
      refine Subtype.ext ?_
      dsimp only
      rw [hx]; abel
    have hy' : (⟨(y.1 : H →L[ℂ] H) - 1, y.2⟩ : traceClassIdeal H) =
        ⟨v * u, mul_mem_traceClassIdeal_of_hs hv hu⟩ := by
      refine Subtype.ext ?_
      dsimp only
      rw [hy]; abel
    rw [hx', hy']
    exact fredholmDet_sylvester_hs hu hv

/-- Genuine infinite-dimensional `RelDetSystem` on `HResAlg` with `C = ℂˣ` using
`FredholmDeterminantTraceClass.fredholmDet`. -/
noncomputable def hresRelDetSystem : RelDetSystem hresSchattenIdealPair ℂˣ where
  det₁ :=
    { toFun := fun x =>
        Units.mk0
          (fredholmDet ⟨((x.1 : HResAlg).1) - 1, x.2⟩)
          ((fredholmDet_ne_zero_iff_isUnit ⟨((x.1 : HResAlg).1) - 1, x.2⟩).mpr (by
            have h1 : (1 : Ell2Int →L[ℂ] Ell2Int) + (((x.1 : HResAlg).1) - 1) =
                ((x.1 : HResAlg).1) := by abel
            rw [h1]
            exact (Units.map HResSubring.subtype.toMonoidHom x.1).isUnit))
      map_one' := by
        ext
        have h0 : (⟨(((1 : TCUnit hresSchattenIdealPair).1 : HResAlg).1) - 1,
            (1 : TCUnit hresSchattenIdealPair).2⟩ : traceClassIdeal Ell2Int) = 0 := by
          ext1; simp
        change fredholmDet ⟨(((1 : TCUnit hresSchattenIdealPair).1 : HResAlg).1) - 1,
          (1 : TCUnit hresSchattenIdealPair).2⟩ = 1
        rw [h0, fredholmDet_zero]
      map_mul' := fun x y => by
        ext
        change fredholmDet ⟨(((x * y : TCUnit hresSchattenIdealPair).1 : HResAlg).1) - 1,
            (x * y).2⟩ =
          fredholmDet ⟨((x.1 : HResAlg).1) - 1, x.2⟩ *
            fredholmDet ⟨((y.1 : HResAlg).1) - 1, y.2⟩
        rw [← fredholmDet_mul]
        congr 1
        refine Subtype.ext ?_
        dsimp only
        have hxy : (((x * y : TCUnit hresSchattenIdealPair).1 : HResAlg).1) =
            (x.1 : HResAlg).1 * (y.1 : HResAlg).1 := rfl
        rw [hxy]
        simp only [mul_sub, sub_mul, one_mul, mul_one]
        abel }
  det₁_conj g x := by
    ext
    change fredholmDet ⟨(((g * x.1 * g⁻¹ : HResAlgˣ) : HResAlg).1) - 1,
        (tcUnitSubgroup_normal hresSchattenIdealPair).conj_mem x.1 x.2 g⟩ =
      fredholmDet ⟨((x.1 : HResAlg).1) - 1, x.2⟩
    have hg_inv : (g : HResAlg).1 * ((g⁻¹ : HResAlgˣ) : HResAlg).1 = 1 := by
      rw [← HResSubring.coe_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, OneMemClass.coe_one]
    have hinv_g : ((g⁻¹ : HResAlgˣ) : HResAlg).1 * (g : HResAlg).1 = 1 := by
      rw [← HResSubring.coe_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, OneMemClass.coe_one]
    have hconj : (((g * x.1 * g⁻¹ : HResAlgˣ) : HResAlg).1) - 1 =
        (g : HResAlg).1 * ((((x.1 : HResAlg).1) - 1) * ((g⁻¹ : HResAlgˣ) : HResAlg).1) := by
      rw [Units.val_mul, Units.val_mul, HResSubring.coe_mul, HResSubring.coe_mul]
      calc (g : HResAlg).1 * (x.1 : HResAlg).1 * ((g⁻¹ : HResAlgˣ) : HResAlg).1 - 1
          = (g : HResAlg).1 * (x.1 : HResAlg).1 * ((g⁻¹ : HResAlgˣ) : HResAlg).1 -
              (g : HResAlg).1 * ((g⁻¹ : HResAlgˣ) : HResAlg).1 := by rw [hg_inv]
        _ = (g : HResAlg).1 * ((((x.1 : HResAlg).1) - 1) *
              ((g⁻¹ : HResAlgˣ) : HResAlg).1) := by
              simp only [mul_sub, sub_mul, one_mul, mul_assoc]
    let K' : traceClassIdeal Ell2Int :=
      ⟨(((x.1 : HResAlg).1) - 1) * ((g⁻¹ : HResAlgˣ) : HResAlg).1,
        mul_right_mem_traceClassIdeal _ x.2⟩
    have hsyl := fredholmDet_sylvester (g : HResAlg).1 K'
    have hL : (⟨(((g * x.1 * g⁻¹ : HResAlgˣ) : HResAlg).1) - 1,
        (tcUnitSubgroup_normal hresSchattenIdealPair).conj_mem x.1 x.2 g⟩ :
        traceClassIdeal Ell2Int) =
        ⟨(g : HResAlg).1 * K'.1, mul_left_mem_traceClassIdeal _ K'.2⟩ :=
      Subtype.ext hconj
    have hR : (⟨K'.1 * (g : HResAlg).1, mul_right_mem_traceClassIdeal _ K'.2⟩ :
        traceClassIdeal Ell2Int) = ⟨((x.1 : HResAlg).1) - 1, x.2⟩ := by
      ext1
      dsimp only [K']
      rw [mul_assoc, hinv_g, mul_one]
    rw [hL, hsyl, hR]
  det₁_sylvester {u v} hu hv x y hx hy := by
    ext
    change fredholmDet ⟨((x.1 : HResAlg).1) - 1, x.2⟩ =
      fredholmDet ⟨((y.1 : HResAlg).1) - 1, y.2⟩
    have hx' : (⟨((x.1 : HResAlg).1) - 1, x.2⟩ : traceClassIdeal Ell2Int) =
        ⟨u.1 * v.1, mul_mem_traceClassIdeal_of_hs hu hv⟩ := by
      refine Subtype.ext ?_
      dsimp only
      have hxv := congrArg Subtype.val hx
      change (x.1 : HResAlg).1 = 1 + u.1 * v.1 at hxv
      rw [hxv]; abel
    have hy' : (⟨((y.1 : HResAlg).1) - 1, y.2⟩ : traceClassIdeal Ell2Int) =
        ⟨v.1 * u.1, mul_mem_traceClassIdeal_of_hs hv hu⟩ := by
      refine Subtype.ext ?_
      dsimp only
      have hyv := congrArg Subtype.val hy
      change (y.1 : HResAlg).1 = 1 + v.1 * u.1 at hyv
      rw [hyv]; abel
    rw [hx', hy']
    exact fredholmDet_sylvester_hs hu hv

end FredholmRelDetSystems

section Ell2GrResConcrete

/-- Restricted general linear group `GL_res(ℓ²(ℤ), P₊, S₂)` on bounded operators. -/
abbrev Ell2GLRes : Type :=
  GLRes (hilbertSchattenIdealPair Ell2Int) hardyProj_idem

/-- Index-0 restricted general linear group `GL_res^0(ℓ²(ℤ), P₊, S₂)`. -/
abbrev Ell2GLResZero : Type :=
  GLResZero (hilbertSchattenIdealPair Ell2Int) hardyProj_idem

/-- Restricted unitary group `U_res(ℓ²(ℤ), P₊, S₂)`. -/
abbrev Ell2URes : Type :=
  URes (hilbertSchattenIdealPair Ell2Int) hardyProj_idem hardyProj_isSelfAdjoint.star_eq
    (fun {_} h => star_mem_hilbertSchmidtIdeal h)

/-- Segal–Wilson determinant central extension `1 → ℂˣ → GL_res^~ → GL_res^0 → 1` on `ℓ²(ℤ)`. -/
abbrev Ell2GLResCentralExt : Type :=
  GLResCentralExt (hilbertSchattenIdealPair Ell2Int) hardyProj_idem
    (hilbertRelDetSystem Ell2Int)

/-- Restricted general linear group `GL_res` on `HResAlg`. -/
abbrev HResGLRes : Type :=
  GLRes hresSchattenIdealPair (Subtype.ext hardyProj_idem : hardyInHRes * hardyInHRes = hardyInHRes)

/-- Index-0 restricted general linear group `GL_res^0` on `HResAlg`. -/
abbrev HResGLResZero : Type :=
  GLResZero hresSchattenIdealPair
    (Subtype.ext hardyProj_idem : hardyInHRes * hardyInHRes = hardyInHRes)

/-- Restricted unitary group `U_res` on `HResAlg`. -/
abbrev HResURes : Type :=
  URes hresSchattenIdealPair (Subtype.ext hardyProj_idem : hardyInHRes * hardyInHRes = hardyInHRes)
    star_hardyInHRes (fun {_} h => hresI2_star h)

/-- Segal–Wilson determinant central extension `1 → ℂˣ → GL_res^~ → GL_res^0 → 1` on `HResAlg`. -/
abbrev HResGLResCentralExt : Type :=
  GLResCentralExt hresSchattenIdealPair
    (Subtype.ext hardyProj_idem : hardyInHRes * hardyInHRes = hardyInHRes) hresRelDetSystem

/-- Genuine infinite-dimensional bilateral shift unit in `Ell2URes`. -/
noncomputable def ell2ShiftURes : Ell2URes :=
  ⟨⟨shiftOp, by
      constructor
      · rw [ContinuousLinearMap.star_eq_adjoint, shiftOp, shiftPow_adjoint, ← shiftPow_add,
          neg_add_cancel, shiftPow_zero]
      · rw [ContinuousLinearMap.star_eq_adjoint, shiftOp, shiftPow_adjoint, ← shiftPow_add,
          add_neg_cancel, shiftPow_zero]⟩,
    (hilbert_inGlRes_iff hardyProj shiftOp hardyProj_idem).mpr (by
      change hardyProj * shiftOp - shiftOp * hardyProj ∈ hilbertSchmidtIdeal Ell2Int
      rw [hardyProj_comm_shiftOp_eq_rankOne]
      exact rankOne_mem_hs _ _)⟩

/-- Genuine infinite-dimensional bilateral shift in `Ell2GLRes`. -/
noncomputable def ell2ShiftGLRes : Ell2GLRes :=
  uResToGLRes (hilbertSchattenIdealPair Ell2Int) hardyProj_idem hardyProj_isSelfAdjoint.star_eq
    (fun {_} h => star_mem_hilbertSchmidtIdeal h) ell2ShiftURes

/-- Genuine bilateral shift unit in `HResURes`. -/
noncomputable def hresShiftURes : HResURes :=
  ⟨⟨shiftInHRes, by
      constructor
      · rw [star_shiftInHRes]
        refine Subtype.ext ?_
        rw [HResSubring.coe_mul, OneMemClass.coe_one,
          show (shiftInvInHRes : Ell2Int →L[ℂ] Ell2Int) = ContinuousLinearMap.adjoint shiftOp
            from rfl,
          show (shiftInHRes : Ell2Int →L[ℂ] Ell2Int) = shiftOp from rfl,
          shiftOp, shiftPow_adjoint, ← shiftPow_add, neg_add_cancel, shiftPow_zero]
      · rw [star_shiftInHRes]
        refine Subtype.ext ?_
        rw [HResSubring.coe_mul, OneMemClass.coe_one,
          show (shiftInHRes : Ell2Int →L[ℂ] Ell2Int) = shiftOp from rfl,
          show (shiftInvInHRes : Ell2Int →L[ℂ] Ell2Int) = ContinuousLinearMap.adjoint shiftOp
            from rfl,
          shiftOp, shiftPow_adjoint, ← shiftPow_add, add_neg_cancel, shiftPow_zero]⟩,
    (hres_inGlRes_iff shiftInHRes).mpr shiftInHRes_inGRes⟩

/-- Genuine bilateral shift in `HResGLRes`. -/
noncomputable def hresShiftGLRes : HResGLRes :=
  uResToGLRes hresSchattenIdealPair (Subtype.ext hardyProj_idem) star_hardyInHRes
    (fun {_} h => hresI2_star h) hresShiftURes

theorem ell2GLResCentralExt_exact (x : Ell2GLResCentralExt) :
    glResCentralProj (hilbertSchattenIdealPair Ell2Int) hardyProj_idem
        (hilbertRelDetSystem Ell2Int) x = 1 ↔
      ∃ c : ℂˣ,
        glResCentralIncl (hilbertSchattenIdealPair Ell2Int) hardyProj_idem
          (hilbertRelDetSystem Ell2Int) c = x :=
  glResCentral_exact _ _ _ x

theorem hresGLResCentralExt_exact (x : HResGLResCentralExt) :
    glResCentralProj hresSchattenIdealPair (Subtype.ext hardyProj_idem) hresRelDetSystem x = 1 ↔
      ∃ c : ℂˣ,
        glResCentralIncl hresSchattenIdealPair (Subtype.ext hardyProj_idem) hresRelDetSystem c = x :=
  glResCentral_exact _ _ _ x

end Ell2GrResConcrete

section KacMoodyHeisenbergWitness

private lemma ell2_proj_shift_proj_basis (m n k : ℤ) :
    ⟪ell2Basis k,
      ((hardyProj * shiftPow m * (1 - hardyProj)) *
        ((1 - hardyProj) * shiftPow n * hardyProj)) (ell2Basis k)⟫_ℂ =
      if 0 ≤ k ∧ k + n < 0 ∧ m + n = 0 then (1 : ℂ) else 0 := by
  have hQ : ((1 : Ell2Int →L[ℂ] Ell2Int) - hardyProj) (ell2Basis (k + n)) =
      if k + n < 0 then ell2Basis (k + n) else 0 := by
    simp only [sub_apply, one_apply_eq_self, hardyProj_basis]
    by_cases h : k + n < 0
    · have hnot : ¬ (0 ≤ k + n) := by omega
      simp [h, hnot]
    · have hpos : 0 ≤ k + n := by omega
      simp [h, hpos]
  rw [mul_apply_eq_comp, mul_apply_eq_comp, mul_apply_eq_comp,
    mul_apply_eq_comp, mul_apply_eq_comp, hardyProj_basis]
  by_cases hk0 : 0 ≤ k
  · simp only [hk0, ↓reduceIte, shiftPow_basis, hQ]
    by_cases hkn : k + n < 0
    · simp only [hkn, ↓reduceIte, hQ, shiftPow_basis, hardyProj_basis]
      by_cases hkmn : 0 ≤ k + n + m
      · have horth := orthonormal_iff_ite.mp ell2Basis.orthonormal
        simp only [hkmn, ↓reduceIte, horth]
        by_cases hmn : m + n = 0
        · have heq : k + n + m = k := by omega
          simp [hmn, heq]
        · have hne : k ≠ k + n + m := by omega
          simp [hmn, hne]
      · simp only [hkmn, ↓reduceIte, inner_zero_right]
        have hmn : m + n ≠ 0 := by omega
        simp [hmn]
    · simp only [hkn, ↓reduceIte, map_zero, inner_zero_right, false_and, and_false]
  · simp only [hk0, ↓reduceIte, map_zero, inner_zero_right, false_and]

private lemma opTrace_hardy_shiftPow_block (m n : ℤ) :
    opTrace ((hardyProj * shiftPow m * (1 - hardyProj)) *
        ((1 - hardyProj) * shiftPow n * hardyProj)) =
      if m + n = 0 ∧ 0 ≤ m then (m : ℂ) else 0 := by
  let S := ell2IntSchattenPeirceData
  have hm := S.pxq_mem_I2 (shiftPowInHRes_inGRes m)
  have hn := S.qxp_mem_I2 (shiftPowInHRes_inGRes n)
  have hmem : (hardyProj * shiftPow m * (1 - hardyProj)) *
      ((1 - hardyProj) * shiftPow n * hardyProj) ∈ traceClassIdeal Ell2Int :=
    mul_mem_traceClassIdeal_of_hs hm hn
  rw [opTrace_eq_tsum ell2Basis hmem]
  simp_rw [ell2_proj_shift_proj_basis m n]
  by_cases hmn : m + n = 0
  · by_cases hm0 : 0 ≤ m
    · have hne : n = -m := by omega
      have heq : (fun k : ℤ => if 0 ≤ k ∧ k + n < 0 ∧ m + n = 0 then (1 : ℂ) else 0) =
          fun k : ℤ => if k ∈ Finset.Ico (0 : ℤ) m then (1 : ℂ) else 0 := by
        ext k
        simp only [Finset.mem_Ico, hmn, and_true]
        by_cases h1 : 0 ≤ k <;> by_cases h2 : k < m <;> simp [h1, h2, hne]
      have hsum : (∑ k ∈ Finset.Ico (0 : ℤ) m,
            if k ∈ Finset.Ico (0 : ℤ) m then (1 : ℂ) else 0) =
          ∑ _k ∈ Finset.Ico (0 : ℤ) m, (1 : ℂ) :=
        Finset.sum_congr rfl (fun k hk => by simp [hk])
      rw [heq, tsum_eq_sum (s := Finset.Ico (0 : ℤ) m) (fun k hk => by simp [hk]),
        hsum, Finset.sum_const, Int.card_Ico, sub_zero, nsmul_eq_mul, mul_one]
      simp only [hmn, hm0, and_self, ↓reduceIte]
      norm_cast; exact Int.toNat_of_nonneg hm0
    · have hne : n = -m := by omega
      have hzero : (fun k : ℤ => if 0 ≤ k ∧ k + n < 0 ∧ m + n = 0 then (1 : ℂ) else 0) =
          fun _ => 0 := by
        ext k
        have : ¬ (0 ≤ k ∧ k + n < 0 ∧ m + n = 0) := by omega
        simp [this]
      rw [hzero, tsum_zero]
      simp [hm0]
  · have hzero : (fun k : ℤ => if 0 ≤ k ∧ k + n < 0 ∧ m + n = 0 then (1 : ℂ) else 0) =
        fun _ => 0 := by
      ext k; simp [hmn]
    rw [hzero, tsum_zero]
    simp [hmn]

/-- **Kac–Moody / Heisenberg Law on `ℓ²(ℤ)`:**
for all integer shift powers `U^m, U^n` (`m, n ∈ ℤ`),
`ω_PS(U^m, U^n) = m * δ_{m + n, 0}`. -/
theorem ell2Int_schwinger_shiftPow (m n : ℤ) :
    ell2IntSchattenPeirceData.schwingerCocycle (shiftPowInHRes m) (shiftPowInHRes n) =
      if m + n = 0 then (m : ℂ) else 0 := by
  let S := ell2IntSchattenPeirceData
  have hmem1 : (S.P * shiftPowInHRes m * S.Q * (S.Q * shiftPowInHRes n * S.P)) ∈ hresI1 :=
    S.I2_mul_I2 (S.pxq_mem_I2 (shiftPowInHRes_inGRes m))
      (S.qxp_mem_I2 (shiftPowInHRes_inGRes n))
  have hmem2 : (S.P * shiftPowInHRes n * S.Q * (S.Q * shiftPowInHRes m * S.P)) ∈ hresI1 :=
    S.I2_mul_I2 (S.pxq_mem_I2 (shiftPowInHRes_inGRes n))
      (S.qxp_mem_I2 (shiftPowInHRes_inGRes m))
  change renormTrace (S.P * shiftPowInHRes m * S.Q * (S.Q * shiftPowInHRes n * S.P)) -
      renormTrace (S.P * shiftPowInHRes n * S.Q * (S.Q * shiftPowInHRes m * S.P)) = _
  rw [renormTrace_eq_opTrace_of_mem hmem1, renormTrace_eq_opTrace_of_mem hmem2]
  change opTrace ((hardyProj * shiftPow m * (1 - hardyProj)) *
      ((1 - hardyProj) * shiftPow n * hardyProj)) -
    opTrace ((hardyProj * shiftPow n * (1 - hardyProj)) *
      ((1 - hardyProj) * shiftPow m * hardyProj)) = _
  rw [opTrace_hardy_shiftPow_block m n, opTrace_hardy_shiftPow_block n m]
  by_cases hmn : m + n = 0
  · have hnm : n + m = 0 := by omega
    by_cases hm0 : 0 ≤ m
    · by_cases hm_eq : m = 0
      · subst hm_eq
        have hn0 : n = 0 := by omega
        subst hn0
        simp
      · have hn0 : ¬ (0 ≤ n) := by omega
        simp [hmn, hnm, hm0, hn0]
    · have hn0 : 0 ≤ n := by omega
      have hnm_val : (n : ℂ) = -(m : ℂ) := by
        have : n = -m := by omega
        rw [this, Int.cast_neg]
      simp [hmn, hnm, hm0, hn0, hnm_val]
  · have hnm : n + m ≠ 0 := by omega
    simp [hmn, hnm]

theorem ell2Int_omegaPS_shiftPow (m n : ℤ) :
    omegaPS hresSchattenIdealPair hardyInHRes (shiftPowInHRes m) (shiftPowInHRes n) =
      if m + n = 0 then (m : ℂ) else 0 := by
  rw [ell2Int_omegaPS_eq_schwingerCocycle (shiftPowInHRes_inGRes m) (shiftPowInHRes_inGRes n)]
  exact ell2Int_schwinger_shiftPow m n

/-- Three-line nontriviality witness in `H²(gl_res(ℓ²(ℤ)), ℂ)` via `omegaPS`:
`[U, U⁻¹] = 0 ⟹ δλ(U, U⁻¹) = 0`, whereas `ω_PS(U, U⁻¹) = 1 ≠ 0`. -/
theorem ell2Int_omegaPS_not_coboundary :
    ¬ ∃ f : HResAlg →+ ℂ, ∀ x y : HResAlg,
      InGlRes hresSchattenIdealPair hardyInHRes x →
      InGlRes hresSchattenIdealPair hardyInHRes y →
        omegaPS hresSchattenIdealPair hardyInHRes x y = -f (x * y - y * x) := by
  rintro ⟨f, hf⟩
  have hU : InGlRes hresSchattenIdealPair hardyInHRes shiftInHRes :=
    (hres_inGlRes_iff shiftInHRes).mpr shiftInHRes_inGRes
  have hUinv : InGlRes hresSchattenIdealPair hardyInHRes shiftInvInHRes :=
    (hres_inGlRes_iff shiftInvInHRes).mpr shiftInvInHRes_inGRes
  have hval := hf shiftInHRes shiftInvInHRes hU hUinv
  have hcomm : shiftInHRes * shiftInvInHRes - shiftInvInHRes * shiftInHRes = 0 :=
    sub_eq_zero.mpr shiftInHRes_comm
  rw [hcomm, map_zero, neg_zero,
    ell2Int_omegaPS_eq_schwingerCocycle shiftInHRes_inGRes shiftInvInHRes_inGRes,
    ell2Int_schwinger_val] at hval
  exact one_ne_zero hval

end KacMoodyHeisenbergWitness

section CentralExtensionNonSplitting

private lemma norm_shiftPow_le_one (k : ℤ) : ‖shiftPow k‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul]
  change ‖(shiftPowLIE k) x‖ ≤ ‖x‖
  rw [(shiftPowLIE k).norm_map]

private lemma norm_one_quarter_shiftOp_lt_one :
    ‖-((1 / 4 : ℂ) • shiftOp)‖ < 1 := by
  rw [norm_neg, norm_smul]
  have hnorm_c : ‖(1 / 4 : ℂ)‖ = 1 / 4 := by norm_num
  have hnorm_u : ‖shiftOp‖ ≤ 1 := norm_shiftPow_le_one 1
  rw [hnorm_c]
  linarith

private lemma norm_one_quarter_shiftAdj_lt_one :
    ‖-((1 / 4 : ℂ) • ContinuousLinearMap.adjoint shiftOp)‖ < 1 := by
  rw [norm_neg, norm_smul, ContinuousLinearMap.adjoint.norm_map]
  have hnorm_c : ‖(1 / 4 : ℂ)‖ = 1 / 4 := by norm_num
  have hnorm_u : ‖shiftOp‖ ≤ 1 := norm_shiftPow_le_one 1
  rw [hnorm_c]
  linarith

/-- Perturbed shift unit `g₁ = 1 + (1/4) U` in `(Ell2Int →L[ℂ] Ell2Int)ˣ`. -/
noncomputable def ell2ShiftPerturbPosUnit : (Ell2Int →L[ℂ] Ell2Int)ˣ :=
  Units.oneSub (-((1 / 4 : ℂ) • shiftOp)) norm_one_quarter_shiftOp_lt_one

/-- Perturbed backward shift unit `g₂ = 1 + (1/4) U⋆` in `(Ell2Int →L[ℂ] Ell2Int)ˣ`. -/
noncomputable def ell2ShiftPerturbNegUnit : (Ell2Int →L[ℂ] Ell2Int)ˣ :=
  Units.oneSub (-((1 / 4 : ℂ) • ContinuousLinearMap.adjoint shiftOp))
    norm_one_quarter_shiftAdj_lt_one

@[simp]
lemma ell2ShiftPerturbPosUnit_val :
    (ell2ShiftPerturbPosUnit : Ell2Int →L[ℂ] Ell2Int) = 1 + (1 / 4 : ℂ) • shiftOp := by
  simp [ell2ShiftPerturbPosUnit, sub_neg_eq_add]

@[simp]
lemma ell2ShiftPerturbNegUnit_val :
    (ell2ShiftPerturbNegUnit : Ell2Int →L[ℂ] Ell2Int) =
      1 + (1 / 4 : ℂ) • ContinuousLinearMap.adjoint shiftOp := by
  simp [ell2ShiftPerturbNegUnit, sub_neg_eq_add]

/-- Lift `1 + (1/4) U` into `Ell2GLRes`. -/
noncomputable def ell2ShiftPerturbPos : Ell2GLRes :=
  ⟨ell2ShiftPerturbPosUnit,
    (inGLRes_iff_inGlRes (hilbertSchattenIdealPair Ell2Int) hardyProj_idem _).mpr
      ((hilbert_inGlRes_iff hardyProj _ hardyProj_idem).mpr (by
        rw [ell2ShiftPerturbPosUnit_val]
        change hardyProj * (1 + (1 / 4 : ℂ) • shiftOp) -
            (1 + (1 / 4 : ℂ) • shiftOp) * hardyProj ∈ hilbertSchmidtIdeal Ell2Int
        have hid : hardyProj * (1 + (1 / 4 : ℂ) • shiftOp) -
            (1 + (1 / 4 : ℂ) • shiftOp) * hardyProj =
            (1 / 4 : ℂ) • (hardyProj * shiftOp - shiftOp * hardyProj) := by
          simp only [mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc,
            smul_sub, add_sub_add_left_eq_sub]
        rw [hid, hardyProj_comm_shiftOp_eq_rankOne]
        exact isHilbertSchmidt_smul _ (rankOne_mem_hs _ _)))⟩

/-- Lift `1 + (1/4) U⋆` into `Ell2GLRes`. -/
noncomputable def ell2ShiftPerturbNeg : Ell2GLRes :=
  ⟨ell2ShiftPerturbNegUnit,
    (inGLRes_iff_inGlRes (hilbertSchattenIdealPair Ell2Int) hardyProj_idem _).mpr
      ((hilbert_inGlRes_iff hardyProj _ hardyProj_idem).mpr (by
        rw [ell2ShiftPerturbNegUnit_val]
        change hardyProj * (1 + (1 / 4 : ℂ) • ContinuousLinearMap.adjoint shiftOp) -
            (1 + (1 / 4 : ℂ) • ContinuousLinearMap.adjoint shiftOp) * hardyProj ∈
            hilbertSchmidtIdeal Ell2Int
        have hid : hardyProj * (1 + (1 / 4 : ℂ) • ContinuousLinearMap.adjoint shiftOp) -
            (1 + (1 / 4 : ℂ) • ContinuousLinearMap.adjoint shiftOp) * hardyProj =
            (1 / 4 : ℂ) • (hardyProj * ContinuousLinearMap.adjoint shiftOp -
              ContinuousLinearMap.adjoint shiftOp * hardyProj) := by
          simp only [mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc,
            smul_sub, add_sub_add_left_eq_sub]
        rw [hid, shiftOp, shiftPow_adjoint]
        exact isHilbertSchmidt_smul _
          (traceClassIdeal_le_hs (hardyProj_comm_shiftPow_mem_traceClass (-1)))))⟩

lemma ell2ShiftPerturb_comm :
    ell2ShiftPerturbPos * ell2ShiftPerturbNeg = ell2ShiftPerturbNeg * ell2ShiftPerturbPos := by
  ext1
  ext1
  change (ell2ShiftPerturbPosUnit : Ell2Int →L[ℂ] Ell2Int) * ell2ShiftPerturbNegUnit =
    (ell2ShiftPerturbNegUnit : Ell2Int →L[ℂ] Ell2Int) * ell2ShiftPerturbPosUnit
  rw [ell2ShiftPerturbPosUnit_val, ell2ShiftPerturbNegUnit_val]
  simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_add,
    smul_smul, shiftOp_comm_shiftOp_adjoint]
  abel

private noncomputable def cornerUnitOfNormLtOne
    {y : Ell2Int →L[ℂ] Ell2Int}
    (hyP : hardyProj * y * hardyProj = y) (hnorm : ‖-y‖ < 1) :
    (CornerRing hardyProj hardyProj_idem)ˣ :=
  let u : (Ell2Int →L[ℂ] Ell2Int)ˣ := Units.oneSub (-y) hnorm
  have hy_left : hardyProj * y = y := by
    calc hardyProj * y = hardyProj * (hardyProj * y * hardyProj) := by rw [hyP]
      _ = (hardyProj * hardyProj) * y * hardyProj := by simp only [mul_assoc]
      _ = y := by rw [hardyProj_idem, hyP]
  have hy_right : y * hardyProj = y := by
    calc y * hardyProj = (hardyProj * y * hardyProj) * hardyProj := by rw [hyP]
      _ = hardyProj * y * (hardyProj * hardyProj) := by simp only [mul_assoc]
      _ = y := by rw [hardyProj_idem, hyP]
  have hQy : (1 - hardyProj) * y = 0 := by
    rw [sub_mul, one_mul, hy_left, sub_self]
  have hyQ : y * (1 - hardyProj) = 0 := by
    rw [mul_sub, mul_one, hy_right, sub_self]
  have hu_val : (u : Ell2Int →L[ℂ] Ell2Int) = 1 + y := by
    simp [u, sub_neg_eq_add]
  have hu_inv : (1 + y) * ((u⁻¹ : (Ell2Int →L[ℂ] Ell2Int)ˣ) : Ell2Int →L[ℂ] Ell2Int) = 1 := by
    rw [← hu_val]; exact u.mul_inv
  have hinv_u : ((u⁻¹ : (Ell2Int →L[ℂ] Ell2Int)ˣ) : Ell2Int →L[ℂ] Ell2Int) * (1 + y) = 1 := by
    rw [← hu_val]; exact u.inv_mul
  have hQ_uinv : (1 - hardyProj) * ((u⁻¹ : (Ell2Int →L[ℂ] Ell2Int)ˣ) : Ell2Int →L[ℂ] Ell2Int) =
      1 - hardyProj := by
    calc (1 - hardyProj) * (u⁻¹ : (Ell2Int →L[ℂ] Ell2Int)ˣ).val
        = ((1 - hardyProj) * (1 + y)) * (u⁻¹ : (Ell2Int →L[ℂ] Ell2Int)ˣ).val := by
            rw [mul_add, mul_one, hQy, add_zero]
      _ = (1 - hardyProj) * ((1 + y) * (u⁻¹ : (Ell2Int →L[ℂ] Ell2Int)ˣ).val) := by
            rw [mul_assoc]
      _ = 1 - hardyProj := by rw [hu_inv, mul_one]
  have huinv_Q : ((u⁻¹ : (Ell2Int →L[ℂ] Ell2Int)ˣ) : Ell2Int →L[ℂ] Ell2Int) * (1 - hardyProj) =
      1 - hardyProj := by
    calc (u⁻¹ : (Ell2Int →L[ℂ] Ell2Int)ˣ).val * (1 - hardyProj)
        = (u⁻¹ : (Ell2Int →L[ℂ] Ell2Int)ˣ).val * ((1 + y) * (1 - hardyProj)) := by
            rw [add_mul, one_mul, hyQ, add_zero]
      _ = ((u⁻¹ : (Ell2Int →L[ℂ] Ell2Int)ˣ).val * (1 + y)) * (1 - hardyProj) := by
            rw [← mul_assoc]
      _ = 1 - hardyProj := by rw [hinv_u, one_mul]
  let valC : CornerRing hardyProj hardyProj_idem :=
    ⟨hardyProj + y, by
      simp only [mul_add, add_mul, hardyProj_idem, hy_left, hy_right]⟩
  let invC : CornerRing hardyProj hardyProj_idem :=
    ⟨hardyProj * (u⁻¹ : (Ell2Int →L[ℂ] Ell2Int)ˣ).val * hardyProj, by
      calc hardyProj * (hardyProj * (u⁻¹ : (Ell2Int →L[ℂ] Ell2Int)ˣ).val * hardyProj) * hardyProj
          = (hardyProj * hardyProj) *
              ((u⁻¹ : (Ell2Int →L[ℂ] Ell2Int)ˣ).val * (hardyProj * hardyProj)) := by
              simp only [mul_assoc]
        _ = hardyProj * (u⁻¹ : (Ell2Int →L[ℂ] Ell2Int)ˣ).val * hardyProj := by
              rw [hardyProj_idem, ← mul_assoc]⟩
  { val := valC
    inv := invC
    val_inv := by
      ext1
      change (hardyProj + y) * (hardyProj * (u⁻¹ : (Ell2Int →L[ℂ] Ell2Int)ˣ).val * hardyProj) =
        hardyProj
      have h1 : (hardyProj + y) * hardyProj = hardyProj + y := by
        rw [add_mul, hardyProj_idem, hy_right]
      calc (hardyProj + y) * (hardyProj * (u⁻¹ : (Ell2Int →L[ℂ] Ell2Int)ˣ).val * hardyProj)
          = ((hardyProj + y) * hardyProj) *
              ((u⁻¹ : (Ell2Int →L[ℂ] Ell2Int)ˣ).val * hardyProj) := by
              simp only [mul_assoc]
        _ = (hardyProj + y) * ((u⁻¹ : (Ell2Int →L[ℂ] Ell2Int)ˣ).val * hardyProj) := by rw [h1]
        _ = ((hardyProj + y) * (u⁻¹ : (Ell2Int →L[ℂ] Ell2Int)ˣ).val) * hardyProj := by
              rw [← mul_assoc]
        _ = ((1 + y) * (u⁻¹ : (Ell2Int →L[ℂ] Ell2Int)ˣ).val -
              (1 - hardyProj) * (u⁻¹ : (Ell2Int →L[ℂ] Ell2Int)ˣ).val) * hardyProj := by
              rw [← sub_mul]
              congr 1
              abel
        _ = (1 - (1 - hardyProj)) * hardyProj := by rw [hu_inv, hQ_uinv]
        _ = hardyProj * hardyProj := by rw [sub_sub_cancel]
        _ = hardyProj := hardyProj_idem
    inv_val := by
      ext1
      change (hardyProj * (u⁻¹ : (Ell2Int →L[ℂ] Ell2Int)ˣ).val * hardyProj) * (hardyProj + y) =
        hardyProj
      have h1 : hardyProj * (hardyProj + y) = hardyProj + y := by
        rw [mul_add, hardyProj_idem, hy_left]
      calc (hardyProj * (u⁻¹ : (Ell2Int →L[ℂ] Ell2Int)ˣ).val * hardyProj) * (hardyProj + y)
          = (hardyProj * (u⁻¹ : (Ell2Int →L[ℂ] Ell2Int)ˣ).val) *
              (hardyProj * (hardyProj + y)) := by
              simp only [mul_assoc]
        _ = (hardyProj * (u⁻¹ : (Ell2Int →L[ℂ] Ell2Int)ˣ).val) * (hardyProj + y) := by rw [h1]
        _ = hardyProj * ((u⁻¹ : (Ell2Int →L[ℂ] Ell2Int)ˣ).val * (hardyProj + y)) := by
              rw [mul_assoc]
        _ = hardyProj * ((u⁻¹ : (Ell2Int →L[ℂ] Ell2Int)ˣ).val * (1 + y) -
              (u⁻¹ : (Ell2Int →L[ℂ] Ell2Int)ˣ).val * (1 - hardyProj)) := by
              rw [← mul_sub]
              congr 2
              abel
        _ = hardyProj * (1 - (1 - hardyProj)) := by rw [hinv_u, huinv_Q]
        _ = hardyProj * hardyProj := by rw [sub_sub_cancel]
        _ = hardyProj := hardyProj_idem }

private lemma norm_hardyProj_le_one : ‖hardyProj‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => ?_
  rw [one_mul]
  have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  have h1 := lp.hasSum_norm hp f
  have h2 := lp.hasSum_norm hp (hardyProj f)
  have hle : ‖hardyProj f‖ ^ (2 : ℝ≥0∞).toReal ≤ ‖f‖ ^ (2 : ℝ≥0∞).toReal := by
    rw [← h2.tsum_eq, ← h1.tsum_eq]
    refine h2.summable.tsum_le_tsum (fun n => ?_) h1.summable
    simp only [hardyProj_apply]
    split_ifs <;> simp
  exact (Real.rpow_le_rpow_iff (norm_nonneg _) (norm_nonneg _) hp).mp hle

private lemma hardyProj_corner_norm_pos :
    ‖-(hardyProj * ((1 / 4 : ℂ) • shiftOp) * hardyProj)‖ < 1 := by
  rw [norm_neg]
  calc ‖hardyProj * ((1 / 4 : ℂ) • shiftOp) * hardyProj‖
      ≤ ‖hardyProj * ((1 / 4 : ℂ) • shiftOp)‖ * ‖hardyProj‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (‖hardyProj‖ * ‖(1 / 4 : ℂ) • shiftOp‖) * ‖hardyProj‖ :=
        mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
    _ ≤ (1 * (1 / 4)) * 1 := by
        have hs : ‖(1 / 4 : ℂ) • shiftOp‖ ≤ 1 / 4 := by
          rw [norm_smul, show ‖(1 / 4 : ℂ)‖ = 1 / 4 by norm_num]
          exact mul_le_of_le_one_right (by norm_num) (norm_shiftPow_le_one 1)
        exact mul_le_mul (mul_le_mul norm_hardyProj_le_one hs (norm_nonneg _) zero_le_one)
          norm_hardyProj_le_one (norm_nonneg _) (by norm_num)
    _ < 1 := by norm_num

private lemma hardyProj_corner_norm_neg :
    ‖-(hardyProj * ((1 / 4 : ℂ) • ContinuousLinearMap.adjoint shiftOp) * hardyProj)‖ < 1 := by
  rw [norm_neg]
  calc ‖hardyProj * ((1 / 4 : ℂ) • ContinuousLinearMap.adjoint shiftOp) * hardyProj‖
      ≤ ‖hardyProj * ((1 / 4 : ℂ) • ContinuousLinearMap.adjoint shiftOp)‖ * ‖hardyProj‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (‖hardyProj‖ * ‖(1 / 4 : ℂ) • ContinuousLinearMap.adjoint shiftOp‖) * ‖hardyProj‖ :=
        mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
    _ ≤ (1 * (1 / 4)) * 1 := by
        have hs : ‖(1 / 4 : ℂ) • ContinuousLinearMap.adjoint shiftOp‖ ≤ 1 / 4 := by
          rw [norm_smul, ContinuousLinearMap.adjoint.norm_map,
            show ‖(1 / 4 : ℂ)‖ = 1 / 4 by norm_num]
          exact mul_le_of_le_one_right (by norm_num) (norm_shiftPow_le_one 1)
        exact mul_le_mul (mul_le_mul norm_hardyProj_le_one hs (norm_nonneg _) zero_le_one)
          norm_hardyProj_le_one (norm_nonneg _) (by norm_num)
    _ < 1 := by norm_num

private lemma hardyProj_corner_norm_prod :
    ‖-(hardyProj * ((1 / 4 : ℂ) • shiftOp +
        (1 / 4 : ℂ) • ContinuousLinearMap.adjoint shiftOp + (1 / 16 : ℂ) • (1 : Ell2Int →L[ℂ] Ell2Int)) *
        hardyProj)‖ < 1 := by
  rw [norm_neg]
  let Z : Ell2Int →L[ℂ] Ell2Int := (1 / 4 : ℂ) • shiftOp +
    (1 / 4 : ℂ) • ContinuousLinearMap.adjoint shiftOp + (1 / 16 : ℂ) • (1 : Ell2Int →L[ℂ] Ell2Int)
  have hZ : ‖Z‖ ≤ 9 / 16 := by
    have h1 : ‖(1 / 4 : ℂ) • shiftOp‖ ≤ 1 / 4 := by
      rw [norm_smul, show ‖(1 / 4 : ℂ)‖ = 1 / 4 by norm_num]
      exact mul_le_of_le_one_right (by norm_num) (norm_shiftPow_le_one 1)
    have h2 : ‖(1 / 4 : ℂ) • ContinuousLinearMap.adjoint shiftOp‖ ≤ 1 / 4 := by
      rw [norm_smul, ContinuousLinearMap.adjoint.norm_map,
        show ‖(1 / 4 : ℂ)‖ = 1 / 4 by norm_num]
      exact mul_le_of_le_one_right (by norm_num) (norm_shiftPow_le_one 1)
    have h3 : ‖(1 / 16 : ℂ) • (1 : Ell2Int →L[ℂ] Ell2Int)‖ ≤ 1 / 16 := by
      rw [norm_smul, show ‖(1 / 16 : ℂ)‖ = 1 / 16 by norm_num]
      have h1_op : ‖(1 : Ell2Int →L[ℂ] Ell2Int)‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by simp
      exact mul_le_of_le_one_right (by norm_num) h1_op
    have hadd12 : ‖(1 / 4 : ℂ) • shiftOp +
          (1 / 4 : ℂ) • ContinuousLinearMap.adjoint shiftOp‖ ≤ 1 / 4 + 1 / 4 :=
      (norm_add_le ((1 / 4 : ℂ) • shiftOp)
          ((1 / 4 : ℂ) • ContinuousLinearMap.adjoint shiftOp)).trans (add_le_add h1 h2)
    have hZ0 : ‖((1 / 4 : ℂ) • shiftOp +
          (1 / 4 : ℂ) • ContinuousLinearMap.adjoint shiftOp) +
          (1 / 16 : ℂ) • (1 : Ell2Int →L[ℂ] Ell2Int)‖ ≤ 9 / 16 := by
      calc ‖((1 / 4 : ℂ) • shiftOp +
            (1 / 4 : ℂ) • ContinuousLinearMap.adjoint shiftOp) +
            (1 / 16 : ℂ) • (1 : Ell2Int →L[ℂ] Ell2Int)‖
          ≤ ‖(1 / 4 : ℂ) • shiftOp +
              (1 / 4 : ℂ) • ContinuousLinearMap.adjoint shiftOp‖ +
              ‖(1 / 16 : ℂ) • (1 : Ell2Int →L[ℂ] Ell2Int)‖ :=
            norm_add_le ((1 / 4 : ℂ) • shiftOp +
                (1 / 4 : ℂ) • ContinuousLinearMap.adjoint shiftOp)
              ((1 / 16 : ℂ) • (1 : Ell2Int →L[ℂ] Ell2Int))
        _ ≤ (1 / 4 + 1 / 4) + 1 / 16 := add_le_add hadd12 h3
        _ = 9 / 16 := by norm_num
    exact hZ0
  calc ‖hardyProj * Z * hardyProj‖
      ≤ ‖hardyProj * Z‖ * ‖hardyProj‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (‖hardyProj‖ * ‖Z‖) * ‖hardyProj‖ :=
        mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
    _ ≤ (1 * (9 / 16)) * 1 :=
        mul_le_mul (mul_le_mul norm_hardyProj_le_one hZ (norm_nonneg _) zero_le_one)
          norm_hardyProj_le_one (norm_nonneg _) (by norm_num)
    _ < 1 := by norm_num

private noncomputable def aPosCorner : (CornerRing hardyProj hardyProj_idem)ˣ :=
  cornerUnitOfNormLtOne
    (by
      calc hardyProj * (hardyProj * ((1 / 4 : ℂ) • shiftOp) * hardyProj) * hardyProj
          = (hardyProj * hardyProj) * (((1 / 4 : ℂ) • shiftOp) * (hardyProj * hardyProj)) := by
              simp only [mul_assoc]
        _ = hardyProj * ((1 / 4 : ℂ) • shiftOp) * hardyProj := by
              rw [hardyProj_idem, ← mul_assoc])
    hardyProj_corner_norm_pos

private noncomputable def aNegCorner : (CornerRing hardyProj hardyProj_idem)ˣ :=
  cornerUnitOfNormLtOne
    (by
      calc hardyProj * (hardyProj * ((1 / 4 : ℂ) • ContinuousLinearMap.adjoint shiftOp) *
              hardyProj) * hardyProj
          = (hardyProj * hardyProj) *
              (((1 / 4 : ℂ) • ContinuousLinearMap.adjoint shiftOp) * (hardyProj * hardyProj)) := by
              simp only [mul_assoc]
        _ = hardyProj * ((1 / 4 : ℂ) • ContinuousLinearMap.adjoint shiftOp) * hardyProj := by
              rw [hardyProj_idem, ← mul_assoc])
    hardyProj_corner_norm_neg

private noncomputable def aProdCorner : (CornerRing hardyProj hardyProj_idem)ˣ :=
  cornerUnitOfNormLtOne
    (by
      calc hardyProj * (hardyProj * ((1 / 4 : ℂ) • shiftOp +
              (1 / 4 : ℂ) • ContinuousLinearMap.adjoint shiftOp +
              (1 / 16 : ℂ) • (1 : Ell2Int →L[ℂ] Ell2Int)) * hardyProj) * hardyProj
          = (hardyProj * hardyProj) * (((1 / 4 : ℂ) • shiftOp +
              (1 / 4 : ℂ) • ContinuousLinearMap.adjoint shiftOp +
              (1 / 16 : ℂ) • (1 : Ell2Int →L[ℂ] Ell2Int)) * (hardyProj * hardyProj)) := by
              simp only [mul_assoc]
        _ = hardyProj * ((1 / 4 : ℂ) • shiftOp +
              (1 / 4 : ℂ) • ContinuousLinearMap.adjoint shiftOp +
              (1 / 16 : ℂ) • (1 : Ell2Int →L[ℂ] Ell2Int)) * hardyProj := by
              rw [hardyProj_idem, ← mul_assoc])
    hardyProj_corner_norm_prod

private lemma aPosCorner_val :
    aPosCorner.1.val = hardyProj * ((ell2ShiftPerturbPos : (Ell2Int →L[ℂ] Ell2Int)ˣ) :
      Ell2Int →L[ℂ] Ell2Int) * hardyProj := by
  change hardyProj + hardyProj * ((1 / 4 : ℂ) • shiftOp) * hardyProj = _
  rw [show ((ell2ShiftPerturbPos : (Ell2Int →L[ℂ] Ell2Int)ˣ) : Ell2Int →L[ℂ] Ell2Int) =
    1 + (1 / 4 : ℂ) • shiftOp from ell2ShiftPerturbPosUnit_val]
  rw [mul_add, add_mul, mul_one, hardyProj_idem]

private lemma aNegCorner_val :
    aNegCorner.1.val = hardyProj * ((ell2ShiftPerturbNeg : (Ell2Int →L[ℂ] Ell2Int)ˣ) :
      Ell2Int →L[ℂ] Ell2Int) * hardyProj := by
  change hardyProj + hardyProj * ((1 / 4 : ℂ) • ContinuousLinearMap.adjoint shiftOp) * hardyProj = _
  rw [show ((ell2ShiftPerturbNeg : (Ell2Int →L[ℂ] Ell2Int)ˣ) : Ell2Int →L[ℂ] Ell2Int) =
    1 + (1 / 4 : ℂ) • ContinuousLinearMap.adjoint shiftOp from ell2ShiftPerturbNegUnit_val]
  rw [mul_add, add_mul, mul_one, hardyProj_idem]

private lemma aProdCorner_val :
    aProdCorner.1.val = hardyProj * (((ell2ShiftPerturbPos * ell2ShiftPerturbNeg : Ell2GLRes) :
      (Ell2Int →L[ℂ] Ell2Int)ˣ) : Ell2Int →L[ℂ] Ell2Int) * hardyProj := by
  change hardyProj + hardyProj * ((1 / 4 : ℂ) • shiftOp +
      (1 / 4 : ℂ) • ContinuousLinearMap.adjoint shiftOp + (1 / 16 : ℂ) • (1 : Ell2Int →L[ℂ] Ell2Int)) *
      hardyProj = _
  rw [GLRes.coe_mul, Units.val_mul]
  change _ = hardyProj * ((ell2ShiftPerturbPosUnit : Ell2Int →L[ℂ] Ell2Int) *
      ell2ShiftPerturbNegUnit) * hardyProj
  rw [ell2ShiftPerturbPosUnit_val, ell2ShiftPerturbNegUnit_val]
  have hid : (1 + (1 / 4 : ℂ) • shiftOp) * (1 + (1 / 4 : ℂ) • ContinuousLinearMap.adjoint shiftOp) =
      1 + ((1 / 4 : ℂ) • shiftOp + (1 / 4 : ℂ) • ContinuousLinearMap.adjoint shiftOp +
        (1 / 16 : ℂ) • (1 : Ell2Int →L[ℂ] Ell2Int)) := by
    have hunit : shiftOp * ContinuousLinearMap.adjoint shiftOp = 1 := by
      rw [shiftOp, shiftPow_adjoint, ← shiftPow_add, add_neg_cancel, shiftPow_zero]
    simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc,
      mul_smul_comm, smul_add, smul_smul, hunit]
    rw [show ((1 / 4 : ℂ) * (1 / 4 : ℂ)) = 1 / 16 by norm_num]
    abel
  conv_rhs => rw [hid, mul_add, add_mul, mul_one, hardyProj_idem]

theorem ell2ShiftPerturbPos_mem_glResZero :
    ell2ShiftPerturbPos ∈ glResZeroSubgroup (hilbertSchattenIdealPair Ell2Int) hardyProj_idem :=
  ⟨⟨ell2ShiftPerturbPos, aPosCorner, by rw [aPosCorner_val, sub_self]; exact (traceClassIdeal Ell2Int).zero_mem⟩, rfl⟩

theorem ell2ShiftPerturbNeg_mem_glResZero :
    ell2ShiftPerturbNeg ∈ glResZeroSubgroup (hilbertSchattenIdealPair Ell2Int) hardyProj_idem :=
  ⟨⟨ell2ShiftPerturbNeg, aNegCorner, by rw [aNegCorner_val, sub_self]; exact (traceClassIdeal Ell2Int).zero_mem⟩, rfl⟩

private lemma one_sub_hardyProj_mul_shiftOp_mul_hardyProj :
    (1 - hardyProj) * shiftOp * hardyProj = 0 := by
  refine ContinuousLinearMap.ext fun f => ?_
  ext m
  simp only [mul_apply_eq_comp, sub_apply, one_apply_eq_self, lp.coeFn_sub, Pi.sub_apply,
    hardyProj_apply, shiftOp, shiftPow_apply, zero_apply, lp.coeFn_zero, Pi.zero_apply]
  by_cases hm : 0 ≤ m
  · simp [hm]
  · have hm1 : ¬ (1 ≤ m) := by omega
    simp [hm, hm1]

private lemma hardyProj_mul_shiftAdj_mul_one_sub_hardyProj :
    hardyProj * ContinuousLinearMap.adjoint shiftOp * (1 - hardyProj) = 0 := by
  refine ContinuousLinearMap.ext fun f => ?_
  ext m
  simp only [mul_apply_eq_comp, sub_apply, one_apply_eq_self, lp.coeFn_sub, Pi.sub_apply,
    hardyProj_apply, shiftOp, shiftPow_adjoint, shiftPow_apply, zero_apply,
    lp.coeFn_zero, Pi.zero_apply]
  by_cases hm : 0 ≤ m
  · have hm1 : 0 ≤ m + 1 := by omega
    simp [hm, hm1]
  · simp [hm]

private lemma hardyProj_mul_shiftOp_mul_one_sub_hardyProj :
    hardyProj * shiftOp * (1 - hardyProj) =
      InnerProductSpace.rankOne ℂ (ell2Basis 0) (ell2Basis (-1)) := by
  have h1 : hardyProj * shiftOp - shiftOp * hardyProj =
      hardyProj * shiftOp * (1 - hardyProj) - (1 - hardyProj) * shiftOp * hardyProj := by
    simp only [mul_sub, sub_mul, mul_one, one_mul, mul_assoc]
    abel
  rw [one_sub_hardyProj_mul_shiftOp_mul_hardyProj, sub_zero] at h1
  rw [← h1, hardyProj_comm_shiftOp_eq_rankOne]

private lemma one_sub_hardyProj_mul_shiftAdj_mul_hardyProj :
    (1 - hardyProj) * ContinuousLinearMap.adjoint shiftOp * hardyProj =
      InnerProductSpace.rankOne ℂ (ell2Basis (-1)) (ell2Basis 0) := by
  have h1 : ContinuousLinearMap.adjoint (hardyProj * shiftOp * (1 - hardyProj)) =
      (1 - hardyProj) * ContinuousLinearMap.adjoint shiftOp * hardyProj := by
    have hPstar : ContinuousLinearMap.adjoint hardyProj = hardyProj :=
      hardyProj_isSelfAdjoint.adjoint_eq
    have hQstar : ContinuousLinearMap.adjoint ((1 : Ell2Int →L[ℂ] Ell2Int) - hardyProj) =
        1 - hardyProj := by
      rw [map_sub, ContinuousLinearMap.adjoint_one, hPstar]
    change ContinuousLinearMap.adjoint ((hardyProj ∘L shiftOp) ∘L (1 - hardyProj)) = _
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp, hQstar, hPstar]
    rfl
  rw [← h1, hardyProj_mul_shiftOp_mul_one_sub_hardyProj]
  refine ContinuousLinearMap.ext fun f => ?_
  refine ext_inner_left ℂ fun y => ?_
  rw [ContinuousLinearMap.adjoint_inner_right, InnerProductSpace.rankOne_apply,
    InnerProductSpace.rankOne_apply, inner_smul_left, inner_smul_right,
    inner_conj_symm, mul_comm]

private lemma aNegCorner_eq_adjoint_aPosCorner :
    aNegCorner.1.val = ContinuousLinearMap.adjoint aPosCorner.1.val := by
  rw [aNegCorner_val, aPosCorner_val]
  rw [ell2ShiftPerturbPos, ell2ShiftPerturbNeg]
  dsimp only
  rw [ell2ShiftPerturbPosUnit_val, ell2ShiftPerturbNegUnit_val]
  have hPstar : ContinuousLinearMap.adjoint hardyProj = hardyProj :=
    hardyProj_isSelfAdjoint.adjoint_eq
  have hstar_pert : ContinuousLinearMap.adjoint ((1 : Ell2Int →L[ℂ] Ell2Int) + (1 / 4 : ℂ) • shiftOp) =
      1 + (1 / 4 : ℂ) • ContinuousLinearMap.adjoint shiftOp := by
    rw [map_add, ContinuousLinearMap.adjoint_one, ContinuousLinearMap.adjoint.map_smulₛₗ]
    have hconj : starRingEnd ℂ (1 / 4 : ℂ) = 1 / 4 := by
      have h4 : starRingEnd ℂ (4 : ℂ) = 4 := by exact_mod_cast (Complex.conj_ofReal 4)
      simp [h4]
    rw [hconj]
  rw [← hstar_pert]
  have hcomp : hardyProj * (1 + (1 / 4 : ℂ) • shiftOp) * hardyProj =
      (hardyProj ∘L (1 + (1 / 4 : ℂ) • shiftOp)) ∘L hardyProj := rfl
  rw [hcomp, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp, hPstar]
  rfl

private lemma aNegCorner_inv_eq_adjoint_aPosCorner_inv :
    (aNegCorner⁻¹ : (CornerRing hardyProj hardyProj_idem)ˣ).1.val =
      ContinuousLinearMap.adjoint (aPosCorner⁻¹ : (CornerRing hardyProj hardyProj_idem)ˣ).1.val := by
  have hmul : ContinuousLinearMap.adjoint aPosCorner.1.val *
      ContinuousLinearMap.adjoint
        (aPosCorner⁻¹ : (CornerRing hardyProj hardyProj_idem)ˣ).1.val = hardyProj := by
    change ContinuousLinearMap.adjoint aPosCorner.1.val ∘L
        ContinuousLinearMap.adjoint
          (aPosCorner⁻¹ : (CornerRing hardyProj hardyProj_idem)ˣ).1.val = hardyProj
    rw [← ContinuousLinearMap.adjoint_comp]
    change ContinuousLinearMap.adjoint
      ((aPosCorner⁻¹ : (CornerRing hardyProj hardyProj_idem)ˣ).1.val *
        aPosCorner.1.val) = hardyProj
    have h1 : (aPosCorner⁻¹ : (CornerRing hardyProj hardyProj_idem)ˣ).1.val *
        aPosCorner.1.val = hardyProj := by
      change ((aPosCorner⁻¹ : (CornerRing hardyProj hardyProj_idem)ˣ).1 *
        aPosCorner.1).val = (1 : CornerRing hardyProj hardyProj_idem).val
      rw [Units.inv_mul]
    rw [h1, hardyProj_isSelfAdjoint.adjoint_eq]
  rw [← aNegCorner_eq_adjoint_aPosCorner] at hmul
  have hleft : (aNegCorner⁻¹ : (CornerRing hardyProj hardyProj_idem)ˣ).1.val * hardyProj =
      (aNegCorner⁻¹ : (CornerRing hardyProj hardyProj_idem)ˣ).1.val :=
    (aNegCorner⁻¹ : (CornerRing hardyProj hardyProj_idem)ˣ).1.right_idem
  have hright : hardyProj * ContinuousLinearMap.adjoint
      (aPosCorner⁻¹ : (CornerRing hardyProj hardyProj_idem)ˣ).1.val =
      ContinuousLinearMap.adjoint (aPosCorner⁻¹ : (CornerRing hardyProj hardyProj_idem)ˣ).1.val := by
    have hadj : ContinuousLinearMap.adjoint hardyProj = hardyProj :=
      hardyProj_isSelfAdjoint.adjoint_eq
    have hi : (aPosCorner⁻¹ : (CornerRing hardyProj hardyProj_idem)ˣ).1.val * hardyProj =
        (aPosCorner⁻¹ : (CornerRing hardyProj hardyProj_idem)ˣ).1.val :=
      (aPosCorner⁻¹ : (CornerRing hardyProj hardyProj_idem)ˣ).1.right_idem
    have h2 := congrArg ContinuousLinearMap.adjoint hi
    change ContinuousLinearMap.adjoint
        ((aPosCorner⁻¹ : (CornerRing hardyProj hardyProj_idem)ˣ).1.val ∘L hardyProj) = _ at h2
    rw [ContinuousLinearMap.adjoint_comp, hadj] at h2
    exact h2
  have hstep : (aNegCorner⁻¹ : (CornerRing hardyProj hardyProj_idem)ˣ).1.val * hardyProj =
      (aNegCorner⁻¹ : (CornerRing hardyProj hardyProj_idem)ˣ).1.val *
        (aNegCorner.1.val * ContinuousLinearMap.adjoint
          (aPosCorner⁻¹ : (CornerRing hardyProj hardyProj_idem)ˣ).1.val) :=
    congrArg ((aNegCorner⁻¹ : (CornerRing hardyProj hardyProj_idem)ˣ).1.val * ·) hmul.symm
  calc (aNegCorner⁻¹ : (CornerRing hardyProj hardyProj_idem)ˣ).1.val
      = (aNegCorner⁻¹ : (CornerRing hardyProj hardyProj_idem)ˣ).1.val * hardyProj := hleft.symm
    _ = (aNegCorner⁻¹ : (CornerRing hardyProj hardyProj_idem)ˣ).1.val *
          (aNegCorner.1.val * ContinuousLinearMap.adjoint
            (aPosCorner⁻¹ : (CornerRing hardyProj hardyProj_idem)ˣ).1.val) := hstep
    _ = ((aNegCorner⁻¹ : (CornerRing hardyProj hardyProj_idem)ˣ).1.val * aNegCorner.1.val) *
          ContinuousLinearMap.adjoint
            (aPosCorner⁻¹ : (CornerRing hardyProj hardyProj_idem)ˣ).1.val := by rw [← mul_assoc]
    _ = hardyProj * ContinuousLinearMap.adjoint
          (aPosCorner⁻¹ : (CornerRing hardyProj hardyProj_idem)ˣ).1.val := by
          have hi2 : (aNegCorner⁻¹ : (CornerRing hardyProj hardyProj_idem)ˣ).1.val *
              aNegCorner.1.val = hardyProj := by
            change ((aNegCorner⁻¹ : (CornerRing hardyProj hardyProj_idem)ˣ).1 *
              aNegCorner.1).val = (1 : CornerRing hardyProj hardyProj_idem).val
            rw [Units.inv_mul]
          rw [hi2]
    _ = ContinuousLinearMap.adjoint
          (aPosCorner⁻¹ : (CornerRing hardyProj hardyProj_idem)ˣ).1.val := hright

private lemma finRankDetOneAdd_smul_rankOne_self (c : ℂ) (v : Ell2Int) (hv : v ≠ 0) :
    finRankDetOneAdd (c • InnerProductSpace.rankOne ℂ v v) =
      1 + c * ((‖v‖ ^ 2 : ℝ) : ℂ) := by
  let F : Ell2Int →L[ℂ] Ell2Int := c • InnerProductSpace.rankOne ℂ v v
  let V : Submodule ℂ Ell2Int := Submodule.span ℂ ({v} : Set Ell2Int)
  have : FiniteDimensional ℂ V := FiniteDimensional.span_of_finite ℂ (Set.finite_singleton v)
  have hV : LinearMap.range F.toLinearMap ≤ V := by
    rintro y ⟨x, rfl⟩
    change c • (⟪v, x⟫_ℂ • v) ∈ V
    rw [smul_smul]
    exact Submodule.smul_mem V _ (Submodule.subset_span rfl)
  rw [finRankDetOneAdd_eq_det_on_submodule hV]
  have hvv : ⟪v, v⟫_ℂ = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
    simp [inner_self_eq_norm_sq_to_K]
  have hres : (1 + F.toLinearMap).restrict (range_one_add_invariant F hV) =
      (1 + c * ((‖v‖ ^ 2 : ℝ) : ℂ)) • (LinearMap.id : V →ₗ[ℂ] V) := by
    refine LinearMap.ext fun ⟨x, hx⟩ => Subtype.ext ?_
    change x + c • (⟪v, x⟫_ℂ • v) = (1 + c * ((‖v‖ ^ 2 : ℝ) : ℂ)) • x
    rcases Submodule.mem_span_singleton.mp hx with ⟨α, rfl⟩
    simp only [inner_smul_right, hvv, smul_smul]
    rw [← add_smul]
    congr 1
    ring
  rw [hres, LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_span_singleton hv, pow_one]

theorem ell2ShiftPerturb_cocycle_rev :
    glResDetCocycle (hilbertSchattenIdealPair Ell2Int) hardyProj_idem
        (hilbertRelDetSystem Ell2Int) aNegCorner aPosCorner aProdCorner
        aNegCorner_val aPosCorner_val
        (by simpa [ell2ShiftPerturb_comm] using aProdCorner_val) = 1 := by
  ext
  change fredholmDet ⟨((cornerLiftHom hardyProj_idem
      (aNegCorner⁻¹ * aProdCorner * aPosCorner⁻¹) : (Ell2Int →L[ℂ] Ell2Int)ˣ) :
      Ell2Int →L[ℂ] Ell2Int) - 1, _⟩ = 1
  have hmul_eq : ((cornerLiftHom hardyProj_idem
      (aNegCorner⁻¹ * aProdCorner * aPosCorner⁻¹) : (Ell2Int →L[ℂ] Ell2Int)ˣ) :
      Ell2Int →L[ℂ] Ell2Int) = 1 := by
    rw [cornerLift_overlap_eq (hilbertSchattenIdealPair Ell2Int) hardyProj_idem
      aNegCorner aPosCorner aProdCorner aNegCorner_val aPosCorner_val
      (by simpa [ell2ShiftPerturb_comm] using aProdCorner_val)]
    have hzero : hardyProj * ((ell2ShiftPerturbNeg : (Ell2Int →L[ℂ] Ell2Int)ˣ) :
        Ell2Int →L[ℂ] Ell2Int) * (1 - hardyProj) = 0 := by
      rw [ell2ShiftPerturbNeg, ell2ShiftPerturbNegUnit_val]
      have hPQ : hardyProj * (1 - hardyProj) = 0 := by
        rw [mul_sub, mul_one, hardyProj_idem, sub_self]
      calc hardyProj * (1 + (1 / 4 : ℂ) • ContinuousLinearMap.adjoint shiftOp) * (1 - hardyProj)
          = hardyProj * (1 - hardyProj) +
              (1 / 4 : ℂ) • (hardyProj * ContinuousLinearMap.adjoint shiftOp * (1 - hardyProj)) := by
              rw [mul_add, add_mul, mul_one, mul_smul_comm, smul_mul_assoc]
        _ = 0 := by
            rw [hPQ, hardyProj_mul_shiftAdj_mul_one_sub_hardyProj, zero_add]
            exact ContinuousLinearMap.ext fun _ => by simp
    rw [hzero, mul_zero, zero_mul, add_zero]
  have h0 : (⟨((cornerLiftHom hardyProj_idem
      (aNegCorner⁻¹ * aProdCorner * aPosCorner⁻¹) : (Ell2Int →L[ℂ] Ell2Int)ˣ) :
      Ell2Int →L[ℂ] Ell2Int) - 1,
      cornerLift_overlap_mem_TC (hilbertSchattenIdealPair Ell2Int) hardyProj_idem
        aNegCorner aPosCorner aProdCorner aNegCorner_val aPosCorner_val
        (by simpa [ell2ShiftPerturb_comm] using aProdCorner_val)⟩ :
      traceClassIdeal Ell2Int) = 0 := by
    refine Subtype.ext ?_
    dsimp only
    rw [hmul_eq, sub_self]
    rfl
  rw [h0, fredholmDet_zero]

theorem ell2ShiftPerturb_cocycle_fwd_ne_one :
    glResDetCocycle (hilbertSchattenIdealPair Ell2Int) hardyProj_idem
        (hilbertRelDetSystem Ell2Int) aPosCorner aNegCorner aProdCorner
        aPosCorner_val aNegCorner_val aProdCorner_val ≠ 1 := by
  let v : Ell2Int := (aPosCorner⁻¹ : (CornerRing hardyProj hardyProj_idem)ˣ).1.val (ell2Basis 0)
  have hv_ne : v ≠ 0 := by
    intro hv0
    have h1 : aPosCorner.1.val v =
        (aPosCorner.1 * (aPosCorner⁻¹ : (CornerRing hardyProj hardyProj_idem)ˣ).1).val
          (ell2Basis 0) := rfl
    rw [Units.mul_inv] at h1
    change aPosCorner.1.val v = hardyProj (ell2Basis 0) at h1
    rw [hv0, map_zero, hardyProj_basis] at h1
    simp only [le_refl, ↓reduceIte] at h1
    exact ell2Basis.orthonormal.ne_zero 0 h1.symm
  have hP_pos : hardyProj * ((ell2ShiftPerturbPos : (Ell2Int →L[ℂ] Ell2Int)ˣ) :
      Ell2Int →L[ℂ] Ell2Int) * (1 - hardyProj) =
      (1 / 4 : ℂ) • InnerProductSpace.rankOne ℂ (ell2Basis 0) (ell2Basis (-1)) := by
    rw [ell2ShiftPerturbPos, ell2ShiftPerturbPosUnit_val]
    have hPQ : hardyProj * (1 - hardyProj) = 0 := by
      rw [mul_sub, mul_one, hardyProj_idem, sub_self]
    calc hardyProj * (1 + (1 / 4 : ℂ) • shiftOp) * (1 - hardyProj)
        = hardyProj * (1 - hardyProj) +
            (1 / 4 : ℂ) • (hardyProj * shiftOp * (1 - hardyProj)) := by
            rw [mul_add, add_mul, mul_one, mul_smul_comm, smul_mul_assoc]
      _ = (1 / 4 : ℂ) • InnerProductSpace.rankOne ℂ (ell2Basis 0) (ell2Basis (-1)) := by
            rw [hPQ, zero_add, hardyProj_mul_shiftOp_mul_one_sub_hardyProj]
  have hQ_neg : (1 - hardyProj) * ((ell2ShiftPerturbNeg : (Ell2Int →L[ℂ] Ell2Int)ˣ) :
      Ell2Int →L[ℂ] Ell2Int) * hardyProj =
      (1 / 4 : ℂ) • InnerProductSpace.rankOne ℂ (ell2Basis (-1)) (ell2Basis 0) := by
    rw [ell2ShiftPerturbNeg, ell2ShiftPerturbNegUnit_val]
    have hQP : (1 - hardyProj) * hardyProj = 0 := by
      rw [sub_mul, one_mul, hardyProj_idem, sub_self]
    calc (1 - hardyProj) * (1 + (1 / 4 : ℂ) • ContinuousLinearMap.adjoint shiftOp) * hardyProj
        = (1 - hardyProj) * hardyProj +
            (1 / 4 : ℂ) • ((1 - hardyProj) * ContinuousLinearMap.adjoint shiftOp * hardyProj) := by
            rw [mul_add, add_mul, mul_one, mul_smul_comm, smul_mul_assoc]
      _ = (1 / 4 : ℂ) • InnerProductSpace.rankOne ℂ (ell2Basis (-1)) (ell2Basis 0) := by
            rw [hQP, zero_add, one_sub_hardyProj_mul_shiftAdj_mul_hardyProj]
  have hF_eq : ((cornerLiftHom hardyProj_idem
      (aPosCorner⁻¹ * aProdCorner * aNegCorner⁻¹) : (Ell2Int →L[ℂ] Ell2Int)ˣ) :
      Ell2Int →L[ℂ] Ell2Int) - 1 = (1 / 16 : ℂ) • InnerProductSpace.rankOne ℂ v v := by
    rw [cornerLift_overlap_eq (hilbertSchattenIdealPair Ell2Int) hardyProj_idem
      aPosCorner aNegCorner aProdCorner aPosCorner_val aNegCorner_val aProdCorner_val,
      add_sub_cancel_left, hP_pos, hQ_neg]
    refine ContinuousLinearMap.ext fun f => ?_
    simp only [mul_apply_eq_comp, smul_apply, InnerProductSpace.rankOne_apply]
    have hinner1 : ∀ a b : ℂ, ⟪ell2Basis (-1), a • b • ell2Basis (-1)⟫_ℂ = a * b := by
      intro a b
      rw [inner_smul_right, inner_smul_right, inner_self_eq_norm_sq_to_K,
        ell2Basis.orthonormal.norm_eq_one]
      norm_num
    have hinner2 : ⟪ell2Basis 0,
        (aNegCorner⁻¹ : (CornerRing hardyProj hardyProj_idem)ˣ).1.val f⟫_ℂ = ⟪v, f⟫_ℂ := by
      dsimp only [v]
      rw [aNegCorner_inv_eq_adjoint_aPosCorner_inv, ContinuousLinearMap.adjoint_inner_right]
    rw [hinner1, hinner2, map_smul, map_smul, smul_smul, smul_smul]
    congr 1
    ring
  have hfin : IsFiniteRank ((1 / 16 : ℂ) • InnerProductSpace.rankOne ℂ v v) :=
    isFiniteRank_smul _ (isFiniteRank_rankOne v v)
  intro h1
  have hval := congrArg (fun c : ℂˣ => (c : ℂ)) h1
  change fredholmDet ⟨((cornerLiftHom hardyProj_idem
      (aPosCorner⁻¹ * aProdCorner * aNegCorner⁻¹) : (Ell2Int →L[ℂ] Ell2Int)ˣ) :
      Ell2Int →L[ℂ] Ell2Int) - 1, _⟩ = 1 at hval
  have hsub : (⟨((cornerLiftHom hardyProj_idem
      (aPosCorner⁻¹ * aProdCorner * aNegCorner⁻¹) : (Ell2Int →L[ℂ] Ell2Int)ˣ) :
      Ell2Int →L[ℂ] Ell2Int) - 1,
      cornerLift_overlap_mem_TC (hilbertSchattenIdealPair Ell2Int) hardyProj_idem
        aPosCorner aNegCorner aProdCorner aPosCorner_val aNegCorner_val aProdCorner_val⟩ :
      traceClassIdeal Ell2Int) =
      ⟨(1 / 16 : ℂ) • InnerProductSpace.rankOne ℂ v v, isFiniteRank_mem_traceClassIdeal hfin⟩ :=
    Subtype.ext hF_eq
  rw [hsub, fredholmDet_eq_finRankDetOneAdd hfin, finRankDetOneAdd_smul_rankOne_self _ v hv_ne] at hval
  have hzero : (1 / 16 : ℂ) * ((‖v‖ ^ 2 : ℝ) : ℂ) = 0 := add_eq_left.mp hval
  rcases mul_eq_zero.mp hzero with h16 | hvsq
  · norm_num at h16
  · have hvsq_r : ‖v‖ ^ 2 = 0 := by exact_mod_cast hvsq
    exact hv_ne (norm_eq_zero.mp (sq_eq_zero_iff.mp hvsq_r))

/-- **Non-abelian central commutator in `Ell2GLResCentralExt`:**
even though `g₁ = 1 + (1/4) U` and `g₂ = 1 + (1/4) U⋆` commute in `Ell2GLRes`, their big-cell
lifts have a strictly non-trivial commutator `[s(g₁), s(g₂)] ≠ 1` in `Ell2GLResCentralExt`. -/
theorem ell2GLResCentralExt_commutator_ne_one :
    let s₁ := glResBigCellSection (hilbertSchattenIdealPair Ell2Int) hardyProj_idem
      (hilbertRelDetSystem Ell2Int) ell2ShiftPerturbPos aPosCorner aPosCorner_val
    let s₂ := glResBigCellSection (hilbertSchattenIdealPair Ell2Int) hardyProj_idem
      (hilbertRelDetSystem Ell2Int) ell2ShiftPerturbNeg aNegCorner aNegCorner_val
    s₁ * s₂ * s₁⁻¹ * s₂⁻¹ ≠ 1 := by
  intro s₁ s₂ hcomm1
  rw [glResBigCellSection_commutator (hilbertSchattenIdealPair Ell2Int) hardyProj_idem
    (hilbertRelDetSystem Ell2Int) ell2ShiftPerturb_comm aPosCorner aNegCorner aProdCorner
    aPosCorner_val aNegCorner_val aProdCorner_val,
    ell2ShiftPerturb_cocycle_rev, inv_one, mul_one] at hcomm1
  have hinj := glResCentralIncl_injective (hilbertSchattenIdealPair Ell2Int) hardyProj_idem
    (hilbertRelDetSystem Ell2Int)
  have h1 : glResDetCocycle (hilbertSchattenIdealPair Ell2Int) hardyProj_idem
      (hilbertRelDetSystem Ell2Int) aPosCorner aNegCorner aProdCorner
      aPosCorner_val aNegCorner_val aProdCorner_val = 1 :=
    hinj (hcomm1.trans (glResCentralIncl _ _ _).map_one.symm)
  exact ell2ShiftPerturb_cocycle_fwd_ne_one h1

/-- **Non-Splitting of the Segal–Wilson Central Extension on `ℓ²(ℤ)`:**
the short exact sequence `1 → ℂˣ → Ell2GLResCentralExt → Ell2GLResZero → 1` admits NO group
homomorphism section `σ : Ell2GLResZero →* Ell2GLResCentralExt`. -/
theorem ell2GLResCentralExt_not_split :
    ¬ ∃ σ : Ell2GLResZero →* Ell2GLResCentralExt,
      ∀ x : Ell2GLResZero,
        glResCentralProj (hilbertSchattenIdealPair Ell2Int) hardyProj_idem
          (hilbertRelDetSystem Ell2Int) (σ x) = x := by
  rintro ⟨σ, hσ⟩
  let g₁ : Ell2GLResZero := ⟨ell2ShiftPerturbPos, ell2ShiftPerturbPos_mem_glResZero⟩
  let g₂ : Ell2GLResZero := ⟨ell2ShiftPerturbNeg, ell2ShiftPerturbNeg_mem_glResZero⟩
  let s₁ := glResBigCellSection (hilbertSchattenIdealPair Ell2Int) hardyProj_idem
    (hilbertRelDetSystem Ell2Int) ell2ShiftPerturbPos aPosCorner aPosCorner_val
  let s₂ := glResBigCellSection (hilbertSchattenIdealPair Ell2Int) hardyProj_idem
    (hilbertRelDetSystem Ell2Int) ell2ShiftPerturbNeg aNegCorner aNegCorner_val
  have hker₁ : glResCentralProj (hilbertSchattenIdealPair Ell2Int) hardyProj_idem
      (hilbertRelDetSystem Ell2Int) (s₁ * (σ g₁)⁻¹) = 1 := by
    rw [map_mul, map_inv, hσ g₁]
    have hs₁ : glResCentralProj (hilbertSchattenIdealPair Ell2Int) hardyProj_idem
        (hilbertRelDetSystem Ell2Int) s₁ = g₁ := rfl
    rw [hs₁, mul_inv_cancel]
  have hker₂ : glResCentralProj (hilbertSchattenIdealPair Ell2Int) hardyProj_idem
      (hilbertRelDetSystem Ell2Int) (s₂ * (σ g₂)⁻¹) = 1 := by
    rw [map_mul, map_inv, hσ g₂]
    have hs₂ : glResCentralProj (hilbertSchattenIdealPair Ell2Int) hardyProj_idem
        (hilbertRelDetSystem Ell2Int) s₂ = g₂ := rfl
    rw [hs₂, mul_inv_cancel]
  rcases (ell2GLResCentralExt_exact (s₁ * (σ g₁)⁻¹)).mp hker₁ with ⟨c₁, hc₁⟩
  rcases (ell2GLResCentralExt_exact (s₂ * (σ g₂)⁻¹)).mp hker₂ with ⟨c₂, hc₂⟩
  have hs₁_eq : s₁ =
      glResCentralIncl (hilbertSchattenIdealPair Ell2Int) hardyProj_idem
        (hilbertRelDetSystem Ell2Int) c₁ * σ g₁ := by
    calc s₁ = (s₁ * (σ g₁)⁻¹) * σ g₁ := by group
      _ = glResCentralIncl _ _ _ c₁ * σ g₁ := by rw [hc₁]
  have hs₂_eq : s₂ =
      glResCentralIncl (hilbertSchattenIdealPair Ell2Int) hardyProj_idem
        (hilbertRelDetSystem Ell2Int) c₂ * σ g₂ := by
    calc s₂ = (s₂ * (σ g₂)⁻¹) * σ g₂ := by group
      _ = glResCentralIncl _ _ _ c₂ * σ g₂ := by rw [hc₂]
  have hg_comm : g₁ * g₂ = g₂ * g₁ := Subtype.ext ell2ShiftPerturb_comm
  have hσ_comm : σ g₁ * σ g₂ = σ g₂ * σ g₁ := by
    rw [← map_mul, ← map_mul, hg_comm]
  have hcent₁ := glResCentralIncl_central (hilbertSchattenIdealPair Ell2Int) hardyProj_idem
    (hilbertRelDetSystem Ell2Int) c₁
  have hcent₂ := glResCentralIncl_central (hilbertSchattenIdealPair Ell2Int) hardyProj_idem
    (hilbertRelDetSystem Ell2Int) c₂
  have hs_comm : s₁ * s₂ = s₂ * s₁ := by
    rw [hs₁_eq, hs₂_eq]
    let z₁ := glResCentralIncl (hilbertSchattenIdealPair Ell2Int) hardyProj_idem
      (hilbertRelDetSystem Ell2Int) c₁
    let z₂ := glResCentralIncl (hilbertSchattenIdealPair Ell2Int) hardyProj_idem
      (hilbertRelDetSystem Ell2Int) c₂
    calc (z₁ * σ g₁) * (z₂ * σ g₂)
        = z₁ * (σ g₁ * z₂) * σ g₂ := by group
      _ = z₁ * (z₂ * σ g₁) * σ g₂ := by rw [hcent₂]
      _ = (z₁ * z₂) * (σ g₁ * σ g₂) := by group
      _ = (z₂ * z₁) * (σ g₂ * σ g₁) := by rw [← map_mul, mul_comm c₁ c₂, map_mul, hσ_comm]
      _ = z₂ * (z₁ * σ g₂) * σ g₁ := by group
      _ = z₂ * (σ g₂ * z₁) * σ g₁ := by rw [hcent₁]
      _ = (z₂ * σ g₂) * (z₁ * σ g₁) := by group
  have htriv : s₁ * s₂ * s₁⁻¹ * s₂⁻¹ = 1 := by
    rw [hs_comm]
    group
  exact ell2GLResCentralExt_commutator_ne_one htriv

end CentralExtensionNonSplitting

end InfoGeometry.Canonical.Ell2SchattenGrResBridge
