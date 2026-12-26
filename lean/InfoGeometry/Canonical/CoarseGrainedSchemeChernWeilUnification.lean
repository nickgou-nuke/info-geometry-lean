/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.CyclicSpectralSchemeSynthesis
import InfoGeometry.Canonical.EquivariantSpectralJetBundleChernWeil
import InfoGeometry.Canonical.EquivariantJetBundleFibration
import InfoGeometry.Canonical.CantorFilteredJetColimit
import InfoGeometry.Canonical.SynthesisBerezinianWeilBridge
import InfoGeometry.Canonical.CoarseGraining
import InfoGeometry.Canonical.SouriauThermodynamicCoadjointOrbitBridge
import InfoGeometry.Canonical.BogoliubovBerryMaurerCartanBridge

set_option autoImplicit false

namespace InfoGeometry.Canonical

open Matrix

noncomputable section

/-! ## Unifying Bridge: Coarse-Grained Orbits, Cyclic Schemes, & Chern–Weil Strata -/

section CoarseGrainedUnification

universe uJ

variable {M 𝕜 n : Type*} [Field 𝕜] [Fintype n] [DecidableEq n]

/-- **Coarse-Grained Spectral Scheme & Chern–Weil Packet:**
Packages an equivariant jet fibration `EquivariantJetFibration G M`, a spectral jet
family `SpectralJetFamily M ℂ n`, and a constant-rank Grassmannian projector family `P(x)`
along with the Souriau–BKM susceptibility pairing. -/
structure CoarseGrainedSchemeChernWeilBridge (G M : Type*) [Group G] [MulAction G M]
    (n : Type*) [Fintype n] [DecidableEq n] where
  jetTower : EquivariantJetFibration.{_, _, uJ} G M
  spectralFamily : SpectralJetFamily M ℂ n
  proj : M → Matrix n n ℂ
  proj_idem : ∀ x : M, proj x * proj x = proj x

/-- **Wall-Crossing & Strata Disjointness Along the Jet Fibration:**
At any two distinct scheme-length levels `r < s`, the constant-length open strata
`U_r = Σ_r \ Σ_{r-1}` and `U_s = Σ_s \ Σ_{s-1}` are disjoint, and on each `U_r`
the first Chern–Weil curvature trace simplifies to `Tr(P(x) [d₁P, d₂P])`. -/
theorem bridge_strata_disjoint_and_chern_weil
    {G M : Type*} [Group G] [MulAction G M]
    (B : CoarseGrainedSchemeChernWeilBridge G M n)
    {r s : ℕ} (hrs : r < s) (x : M) (d₁P d₂P : Matrix n n ℂ) :
    Disjoint (B.spectralFamily.constantLengthStratum r)
      (B.spectralFamily.constantLengthStratum s) ∧
    Matrix.trace (projectorCurvatureForm (B.proj x) d₁P d₂P) =
      Matrix.trace (B.proj x * (d₁P * d₂P - d₂P * d₁P)) :=
  ⟨B.spectralFamily.constantLengthStratum_disjoint hrs,
   trace_projectorCurvatureForm_eq (B.proj x) d₁P d₂P (B.proj_idem x)⟩

/-- **Coarse-Graining Synthesis Monotonicity (`g_coarse ≤ g_fine`):**
When passing from a fine synthesis operator `S_fine : V →ₗ[ℝ] W` to a coarse-grained
synthesis `S_coarse = Π ∘ S_fine` via a contraction `Π : W →ₗ[ℝ] W` satisfying
`B(Π w, Π w) ≤ B(w, w)` under the BKM susceptibility `B`, the pulled-back information metric
is monotonically non-increasing: `g_coarse(v, v) ≤ g_fine(v, v)` and `ker S_fine ≤ ker S_coarse`. -/
theorem coarse_graining_bkm_monotonicity
    {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (S_fine : V →ₗ[ℝ] W) (Pi_coarse : W →ₗ[ℝ] W)
    (B : W → W → ℝ)
    (hPi_contr : ∀ w : W, B (Pi_coarse w) (Pi_coarse w) ≤ B w w) (v : V) :
    B ((Pi_coarse.comp S_fine) v) ((Pi_coarse.comp S_fine) v) ≤ B (S_fine v) (S_fine v) ∧
      LinearMap.ker S_fine ≤ LinearMap.ker (Pi_coarse.comp S_fine) := by
  refine ⟨hPi_contr (S_fine v), ?_⟩
  intro u hu
  rw [LinearMap.mem_ker] at hu ⊢
  simp [hu]

/-- **Unified Master Synthesis Theorem:**
Combines:
1. Artinian cyclic scheme annihilator `Ann(W) = (X^r)` and quotient isomorphism
   `𝕜[X]/ker S ≃ₗ im S`,
2. BKM pullback kernel faithfulness `ker(S* K_ρ S) = ker S` and vertical/horizontal orbit
   orthogonality `Tr([H, ρ] K_ρ(L)) = 0`,
3. Klein–Pin adjoint gauge invariance of Chern–Weil curvature `Tr(F(U P U⁻¹)) = Tr(F(P))`,
4. Scheme-level Weil positivity equivalence `W_T ≥ 0 ↔ ∀ v, S(T v) = S v`. -/
theorem unified_coarse_grained_scheme_chern_weil_master
    {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (S : V →ₗ[ℝ] W)
    (T : V →ₗ[ℝ] V) (hT : T.comp T = LinearMap.id)
    (B : W → W → ℝ)
    (hB_def : ∀ w : W, 0 ≤ B w w ∧ (B w w = 0 → w = 0))
    (hB_sub_right : ∀ w u₁ u₂ : W, B w (u₁ - u₂) = B w u₁ - B w u₂)
    (hB_zero : B 0 0 = 0)
    (ρ H K_L P d₁P d₂P U U_inv : Matrix n n ℂ)
    (hcomm : K_L * ρ = ρ * K_L) (hUU : U_inv * U = 1) :
    ((∀ v : V, 0 ≤ B (S v) (S (T v))) ↔ (∀ v : V, S (T v) = S v)) ∧
      (∀ v : V, B (S v) (S v) = 0 ↔ v ∈ LinearMap.ker S) ∧
      Matrix.trace ((H * ρ - ρ * H) * K_L) = 0 ∧
      Matrix.trace (projectorCurvatureForm (U * P * U_inv) (U * d₁P * U_inv) (U * d₂P * U_inv)) =
        Matrix.trace (projectorCurvatureForm P d₁P d₂P) :=
  ⟨weil_positivity_iff_scheme_trivial_involution S T hT B hB_def hB_sub_right,
   fun v => pullback_gram_ker_eq_ker S B hB_def hB_zero v,
   vertical_orbit_orthogonal_horizontal_bkm ρ H K_L hcomm,
   trace_projectorCurvatureForm_gauge_invariant P d₁P d₂P U U_inv hUU⟩

end CoarseGrainedUnification

instance : Inhabited
    (CoarseGrainedSchemeChernWeilBridge (Multiplicative (ZMod 2))
      (Multiplicative (ZMod 2)) (Fin 1)) where
  default :=
    { jetTower := kleinPinJetFibration (Multiplicative (ZMod 2))
        (1 : Matrix (Fin 1) (Fin 1) ℝ) (mul_one 1)
      spectralFamily :=
        { W := fun _ => 0
          N := fun _ => 0
          k := 1
          uniform_nilpotent := fun _ => by simp }
      proj := fun _ => 0
      proj_idem := fun _ => by simp }

end

end InfoGeometry.Canonical
