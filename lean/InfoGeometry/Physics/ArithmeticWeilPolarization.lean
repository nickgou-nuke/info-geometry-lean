/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.FrechetJetPolarization
import InfoGeometry.Canonical.LieJordanLeibnizDerivation
import InfoGeometry.Canonical.OnsagerCasimirPolarization
import InfoGeometry.Canonical.ModularFrechetKuboMori
import InfoGeometry.Canonical.DrazinPolarizedFunctionalCalculus
import InfoGeometry.Canonical.PeirceQuantumGeometricTensor
import InfoGeometry.Canonical.EquivariantWeilTransport
import InfoGeometry.Physics.SpectralCoverWeilCorrespondence

set_option autoImplicit false
noncomputable section

namespace InfoGeometry.Physics.ArithmeticWeilPolarization

open InfoGeometry.Canonical
open InfoGeometry.Canonical.FrechetJetPolarization
open InfoGeometry.Canonical.LieJordanLeibnizDerivation
open InfoGeometry.Canonical.OnsagerCasimirPolarization
open InfoGeometry.Canonical.ModularFrechetKuboMori
open InfoGeometry.Canonical.DrazinPolarizedFunctionalCalculus
open InfoGeometry.Canonical.PeirceQuantumGeometricTensor
open InfoGeometry.Canonical.SynthesisFaithfulnessCriterion
open KuboMoriBogoliubov
open scoped BigOperators Matrix

section ReflectedPolarization
variable {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W]

/-- Symmetric polarization of the reflection-twisted Weil form
`B_W(v, w) = (1/2) (B(Sv, STw) + B(Sw, STv))`. -/
def polarizedWeil (B : W →ₗ[ℝ] W →ₗ[ℝ] ℝ) (S : V →ₗ[ℝ] W) (T : V →ₗ[ℝ] V)
    (v w : V) : ℝ :=
  (1 / 2 : ℝ) * (B (S v) (S (T w)) + B (S w) (S (T v)))

theorem polarizedWeil_symm (B : W →ₗ[ℝ] W →ₗ[ℝ] ℝ) (S : V →ₗ[ℝ] W) (T : V →ₗ[ℝ] V)
    (v w : V) :
    polarizedWeil B S T v w = polarizedWeil B S T w v := by
  unfold polarizedWeil; ring

theorem polarizedWeil_diag (B : W →ₗ[ℝ] W →ₗ[ℝ] ℝ) (S : V →ₗ[ℝ] W) (T : V →ₗ[ℝ] V)
    (v : V) :
    polarizedWeil B S T v v = twisted (fun x y => B x y) S T v := by
  unfold polarizedWeil twisted; ring

/-- Polarization recovers `polarizedWeil` from the diagonal twisted Weil form
for any bilinear response `B` (without even assuming symmetry of `B`). -/
theorem polarizedWeil_eq_polarization (B : W →ₗ[ℝ] W →ₗ[ℝ] ℝ)
    (S : V →ₗ[ℝ] W) (T : V →ₗ[ℝ] V) (v w : V) :
    polarizedWeil B S T v w =
      (1 / 4 : ℝ) * (twisted (fun x y => B x y) S T (v + w) -
        twisted (fun x y => B x y) S T (v - w)) := by
  unfold polarizedWeil twisted
  simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply]
  ring

/-- On the reflection-odd sector `Tv = -v`, the twisted Weil form equals
minus the thermodynamic quadratic energy. -/
theorem twisted_odd_eq_neg (B : W →ₗ[ℝ] W →ₗ[ℝ] ℝ)
    (S : V →ₗ[ℝ] W) (T : V →ₗ[ℝ] V) {v : V} (hv : T v = -v) :
    twisted (fun x y => B x y) S T v = -B (S v) (S v) := by
  simp only [twisted, hv, map_neg]

/-- On the reflection-even sector `Tv = v`, the twisted Weil form coincides
with the thermodynamic quadratic energy. -/
theorem twisted_even_eq (B : W →ₗ[ℝ] W →ₗ[ℝ] ℝ)
    (S : V →ₗ[ℝ] W) (T : V →ₗ[ℝ] V) {v : V} (hv : T v = v) :
    twisted (fun x y => B x y) S T v = B (S v) (S v) := by
  simp only [twisted, hv]

end ReflectedPolarization

section MasterSynthesis
variable {n A E : Type*} [Fintype n] [DecidableEq n]
    [Ring A] [Algebra ℝ A]
    [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Fréchet–Leibniz–Onsager–Modular Polarization Correspondence Theorem.**
Collects the seven exact polarization bridges from Fréchet Hessians and
Lie–Jordan derivations through Onsager–Casimir entropy production,
Kubo–Mori Duhamel susceptibility, Drazin–Mellin radical jets, and the
Grassmannian quantum geometric tensor to the reflected Weil pairing. -/
theorem frechet_leibniz_onsager_modular_polarization_correspondence
    {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x) (u v : E)
    (X Y H : A) (m : ℕ)
    (L : Matrix n n ℝ) (F G : n → ℝ)
    (rho : FaithfulDensityState n) (M₁ M₂ : Matrix n n ℝ)
    (P : A) (hP : P * P = P)
    (a b : A) (ha : a * P + P * a = a) (hb : b * P + P * b = b)
    {k : ℕ} (hk : 1 ≤ k) (N Q : A) (hN : N ^ k = 0)
    (p : ℝ) (r : ℕ) (ρ : ℝ) (j : ℕ)
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (S : V →ₗ[ℝ] Matrix n n ℝ) (T : V →ₗ[ℝ] V) (w : V) (hw : T w = -w) :
    -- 1. Fréchet Hessian polarization
    (iteratedFDeriv ℝ 2 f x ![u, v] =
      (1 / 4 : ℝ) * (iteratedFDeriv ℝ 2 f x ![u + v, u + v] -
        iteratedFDeriv ℝ 2 f x ![u - v, u - v])) ∧
    -- 2. Lie–Jordan split & higher inner-derivation Leibniz rule
    (X * Y = jordanProd X Y + (1 / 2 : ℝ) • lieBracket X Y ∧
      (innerDeriv H)^[m] (X * Y) =
        ∑ i ∈ Finset.range (m + 1),
          (Nat.choose m i : ℝ) • ((innerDeriv H)^[i] X * (innerDeriv H)^[m - i] Y)) ∧
    -- 3. Onsager symmetric entropy-production polarization
    (dotProduct F ((onsagerSym L).mulVec G) =
      (1 / 4 : ℝ) * (entropyProd L (F + G) - entropyProd L (F - G))) ∧
    -- 4. Kubo–Mori Duhamel susceptibility = BKM metric & exact log-exp inverse
    (duhamelBilin rho M₁ M₂ = rho.bkmBilinForm M₁ M₂ ∧
      duhamelExp rho (duhamelLog rho M₁) = M₁) ∧
    -- 5. Drazin radical regularized exponential & Mellin derivative jet
    (N * radicalExprel k N Q = radicalExp k N Q - Q ∧
      iteratedDeriv j (mellinResponse p r) ρ =
        ((r : ℝ) * Real.log p) ^ j * mellinResponse p r ρ) ∧
    -- 6. Peirce quantum geometric tensor curvature = Maurer–Cartan curvature
    qgtCurvature P a b = ProjectorChernWeilBianchi.curvature P a b ∧
    -- 7. Reflection-odd Weil sign flip against positive Kubo–Mori energy
    twisted (fun A B => rho.bkmBilinForm A B) S T w = -rho.bkmBilinForm (S w) (S w) := by
  exact ⟨frechet_hessian_polarization hf u v,
    ⟨mul_eq_jordan_add_lie X Y, innerDeriv_iterated_leibniz H m X Y⟩,
    onsagerSym_polarization L F G,
    ⟨duhamelBilin_eq_bkmBilinForm rho M₁ M₂, duhamelExp_duhamelLog rho M₁⟩,
    ⟨mul_radicalExprel k hk N Q hN, iteratedDeriv_mellinResponse p r j ρ⟩,
    qgtCurvature_eq_curvature P a b hP ha hb,
    twisted_odd_eq_neg rho.bkmBilinForm S T hw⟩

end MasterSynthesis

end InfoGeometry.Physics.ArithmeticWeilPolarization
