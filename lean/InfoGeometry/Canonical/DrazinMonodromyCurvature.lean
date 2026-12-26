/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.BerezinianHolonomyTransport
import InfoGeometry.Canonical.SynthesisQuotientGeometry
import InfoGeometry.Physics.ChiralCyclicSpectralSchemeBridge

set_option autoImplicit false
noncomputable section
namespace InfoGeometry.Canonical.DrazinMonodromyCurvature
open ProjectorChernWeilBianchi
open scoped BigOperators
open KuboMoriBogoliubov

variable {n : Type*} [Fintype n] [DecidableEq n]
local notation "Mat" => Matrix n n ℝ

/-- Graded distributional jet before taking its trace. Q is the radical
projector; a,b are the two covariant tangent directions at Q. -/
def jet (Gamma Q a b N : Mat) (j : ℕ) : Mat :=
  Gamma*curvature Q a b*N^j*Q

theorem jet_transport (U : Matˣ) (Gamma Q a b N : Mat) (j : ℕ) :
    jet (adjoint U Gamma) (adjoint U Q) (adjoint U a) (adjoint U b)
      (adjoint U N) j=adjoint U (jet Gamma Q a b N j) := by
  simp only [jet,curvature_covariant,adjoint_pow,adjoint_mul]

theorem jet_trace_transport (U : Matˣ) (Gamma Q a b N : Mat) (j : ℕ) :
    (jet (adjoint U Gamma) (adjoint U Q) (adjoint U a) (adjoint U b)
      (adjoint U N) j).trace = (jet Gamma Q a b N j).trace := by
  rw [jet_transport,trace_adjoint]

theorem jet_truncates (Gamma Q a b N : Mat) (k j : ℕ)
    (hN : N^k=0) (hj : k≤j) : jet Gamma Q a b N j=0 := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hj
  simp [jet,pow_add,hN]

/-- Comparison with the actual prior chiral-Hodge-Drazin owner.
The user's Peirce direction convention is specified explicitly. -/
theorem chiral_owner_jet
    (T : InfoGeometry.Physics.ChiralHodgeDiracDrazinBerezinianBridge.ChiralHodgeDrazinTriple n)
    (A B a b : Mat) (h : curvature T.Q a b=T.peirceCurvature A B) (j : ℕ) :
    jet T.Γ T.Q a b T.N j =
      InfoGeometry.Physics.ChiralCyclicSpectralSchemeBridge.curvatureSeed T A B*T.N^j := by
  rw [InfoGeometry.Physics.ChiralCyclicSpectralSchemeBridge.seed_power]
  simp [jet,h]

/-- Pin signs disappear already at the operator-valued level. -/
theorem jet_pin_sign (U : Matˣ) (Gamma Q a b N : Mat) (j : ℕ) :
    jet (adjoint (-U) Gamma) (adjoint (-U) Q) (adjoint (-U) a)
      (adjoint (-U) b) (adjoint (-U) N) j =
    jet (adjoint U Gamma) (adjoint U Q) (adjoint U a)
      (adjoint U b) (adjoint U N) j := by
  simp only [adjoint_neg_lift]

/-- A simultaneous BKM isometry of curvature features preserves their
full Gram matrix, not only their determinant. -/
theorem jet_gram_transport {i : Type*} [Fintype i] [DecidableEq i]
    (rho tau : FaithfulDensityState n) (U : Matˣ)
    (Gamma Q a b N : Mat) (ord : i → ℕ)
    (hmetric : ∀ X Y, tau.bkmBilinForm (adjoint U X) (adjoint U Y)=
      rho.bkmBilinForm X Y) :
    InfoGeometry.Canonical.DeterminantBerezinianLineBundle.gram tau.bkmBilinForm
      (fun j => jet (adjoint U Gamma) (adjoint U Q) (adjoint U a)
        (adjoint U b) (adjoint U N) (ord j)) =
    InfoGeometry.Canonical.DeterminantBerezinianLineBundle.gram rho.bkmBilinForm
      (fun j => jet Gamma Q a b N (ord j)) := by
  ext i j
  simp only [InfoGeometry.Canonical.DeterminantBerezinianLineBundle.gram,
    jet_transport,hmetric]

/-- Coefficient synthesis of individual curvature jets. Different sheets
may have different nilpotent radicals or observable seeds. -/
def synthesis {I : Type*} [Fintype I] (f : I → Mat) : (I → ℝ) →ₗ[ℝ] Mat where
  toFun v := ∑ i, v i • f i
  map_add' v w := by simp [Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' c v := by
    simp [Pi.smul_apply,smul_smul,Finset.smul_sum]

theorem synthesis_transport {I : Type*} [Fintype I] (f : I → Mat)
    (U : Mat →ₗ[ℝ] Mat) (v : I → ℝ) :
    synthesis (fun i => U (f i)) v=U (synthesis f v) := by
  change _ = U (∑ i, v i • f i)
  simp [synthesis,map_sum,map_smul]

end InfoGeometry.Canonical.DrazinMonodromyCurvature
