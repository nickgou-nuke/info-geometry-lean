/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.WeakOperatorTopology
import Mathlib.Topology.Algebra.Module.Spaces.PointwiseConvergenceCLM

/-!
# General von Neumann Double Commutant Theorem (`M'' = cl_SOT(M) = cl_WOT(M)`)

Proves the full von Neumann bicommutant theorem for an arbitrary unital `⋆`-subalgebra
`M : StarSubalgebra ℂ (H →L[ℂ] H)` on any complex Hilbert space `H`:

1. **SOT / WOT Topology Comparison:**
   Constructs `sotClosure` (via `PointwiseConvergenceCLM` `H →Lₚₜ[ℂ] H`) and `wotClosure`
   (via `ContinuousLinearMapWOT` `H →WOT[ℂ] H`), proves continuity of the identity transfer
   `SOT H → WOT H`, and deduces `sotClosure S ⊆ wotClosure S`.
2. **WOT-Closedness of Commutants:**
   Proves `{T : WOT H | T.toCLM * B = B * T.toCLM}` is WOT-closed for any `B : H →L[ℂ] H`,
   hence `Set.centralizer S` is WOT-closed and `wotClosure S ⊆ Set.centralizer (Set.centralizer S)`.
3. **One-Vector Cyclic Subspace Projection Lemma:**
   For any `x : H`, proves the orthogonal projection onto `closure (M x)` lies in `M'`, so
   `T ∈ M''` satisfies `T x ∈ closure (M x)`.
4. **Finite-Tuple Amplification on `PiLp 2 (Fin n → H)`:**
   Constructs the diagonal amplification `diagAmp H n : (H →L[ℂ] H) →⋆ₐ[ℂ] (HilbPow H n →L[ℂ] HilbPow H n)`,
   proves `T ∈ M'' → diagAmp H n T ∈ (diagAmp H n M)''` via coordinate matrix decomposition,
   and deduces `Set.centralizer (Set.centralizer M) ⊆ sotClosure M`.
5. **Main Equivalence:**
   Establishes `M'' = sotClosure M = wotClosure M` and constructs `VonNeumannAlgebra H` from any
   WOT-closed unital `⋆`-subalgebra.
-/

namespace InfoGeometry.Analysis.VonNeumannBicommutant

open scoped Topology InnerProductSpace

universe u

section TopologyAndWOT

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Bounded linear operators `H →L[ℂ] H` equipped with the strong operator topology (SOT). -/
abbrev SOT (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :=
  H →Lₚₜ[ℂ] H

/-- Bounded linear operators `H →L[ℂ] H` equipped with the weak operator topology (WOT). -/
abbrev WOT (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :=
  H →WOT[ℂ] H

/-- Linear equivalence from `H →L[ℂ] H` to `SOT H`. -/
noncomputable def toSOT : (H →L[ℂ] H) ≃ₗ[ℂ] SOT H :=
  ContinuousLinearMap.toUniformConvergenceCLM (RingHom.id ℂ) H {s : Set H | Finite s}

@[simp]
theorem toSOT_apply (A : H →L[ℂ] H) (x : H) : (toSOT A) x = A x :=
  rfl

@[simp]
theorem toSOT_symm_apply (A : SOT H) (x : H) : ((toSOT (H := H)).symm A) x = A x :=
  rfl

/-- Closure of `S : Set (H →L[ℂ] H)` in the strong operator topology. -/
noncomputable def sotClosure (S : Set (H →L[ℂ] H)) : Set (H →L[ℂ] H) :=
  (toSOT (H := H)) ⁻¹' closure ((toSOT (H := H)) '' S)

/-- Closure of `S : Set (H →L[ℂ] H)` in the weak operator topology. -/
noncomputable def wotClosure (S : Set (H →L[ℂ] H)) : Set (H →L[ℂ] H) :=
  ContinuousLinearMapWOT.ofCLM ⁻¹' closure (ContinuousLinearMapWOT.ofCLM '' S)

theorem subset_sotClosure (S : Set (H →L[ℂ] H)) : S ⊆ sotClosure S := by
  intro A hA
  change toSOT A ∈ closure ((toSOT (H := H)) '' S)
  exact subset_closure (Set.mem_image_of_mem _ hA)

theorem subset_wotClosure (S : Set (H →L[ℂ] H)) : S ⊆ wotClosure S := by
  intro A hA
  change ContinuousLinearMapWOT.ofCLM A ∈ closure (ContinuousLinearMapWOT.ofCLM '' S)
  exact subset_closure (Set.mem_image_of_mem _ hA)

/-- Any set of operators is contained in its double commutant. -/
theorem subset_bicommutant (S : Set (H →L[ℂ] H)) :
    S ⊆ Set.centralizer (Set.centralizer S) :=
  Set.subset_centralizer_centralizer

section CompleteWOT

variable [CompleteSpace H]

/-- The identity map from SOT to WOT is continuous. -/
theorem continuous_sotToWot :
    Continuous (fun T : SOT H => ContinuousLinearMapWOT.ofCLM ((toSOT (H := H)).symm T)) := by
  rw [ContinuousLinearMapWOT.continuous_iff]
  intro x y
  have hEval : Continuous (fun T : SOT H => T x) := continuous_eval_const x
  change Continuous (fun T : SOT H => ⟪y, T x⟫_ℂ)
  have hInner : Continuous (fun z : H => ⟪y, z⟫_ℂ) := continuous_const.inner continuous_id
  exact hInner.comp hEval

/-- SOT closure is contained in WOT closure for every set of operators. -/
theorem sotClosure_subset_wotClosure (S : Set (H →L[ℂ] H)) :
    sotClosure S ⊆ wotClosure S := by
  intro T hT
  have hImg :
      (fun A : SOT H => ContinuousLinearMapWOT.ofCLM ((toSOT (H := H)).symm A)) (toSOT T) ∈
        closure ((fun A : SOT H => ContinuousLinearMapWOT.ofCLM ((toSOT (H := H)).symm A)) ''
          ((toSOT (H := H)) '' S)) :=
    image_closure_subset_closure_image continuous_sotToWot (Set.mem_image_of_mem _ hT)
  have hSetEq :
      ((fun A : SOT H => ContinuousLinearMapWOT.ofCLM ((toSOT (H := H)).symm A)) ''
          ((toSOT (H := H)) '' S)) =
        ContinuousLinearMapWOT.ofCLM '' S := by
    ext A
    simp only [Set.mem_image]
    constructor
    · rintro ⟨_, ⟨B, hB, rfl⟩, rfl⟩
      exact ⟨B, hB, rfl⟩
    · rintro ⟨B, hB, rfl⟩
      exact ⟨toSOT B, ⟨B, hB, rfl⟩, rfl⟩
  change ContinuousLinearMapWOT.ofCLM T ∈ closure (ContinuousLinearMapWOT.ofCLM '' S)
  rw [← hSetEq]
  exact hImg

/-- For any fixed `B : H →L[ℂ] H`, the commutant `{T | T * B = B * T}` is closed in WOT. -/
theorem isClosed_commutant_single_wot (B : H →L[ℂ] H) :
    IsClosed {T : WOT H | T.toCLM * B = B * T.toCLM} := by
  have hSet :
      {T : WOT H | T.toCLM * B = B * T.toCLM} =
        ⋂ x : H, ⋂ y : H,
          {T : WOT H | ⟪y, T (B x)⟫_ℂ = ⟪ContinuousLinearMap.adjoint B y, T x⟫_ℂ} := by
    ext T
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · intro hTB x y
      have hx : T.toCLM (B x) = B (T.toCLM x) := congrArg (fun F => F x) hTB
      change ⟪y, T.toCLM (B x)⟫_ℂ = ⟪ContinuousLinearMap.adjoint B y, T.toCLM x⟫_ℂ
      rw [hx]
      exact (ContinuousLinearMap.adjoint_inner_left B (T.toCLM x) y).symm
    · intro hInn
      ext x
      refine ext_inner_left ℂ fun y => ?_
      have hxy := hInn x y
      change ⟪y, T.toCLM (B x)⟫_ℂ = ⟪ContinuousLinearMap.adjoint B y, T.toCLM x⟫_ℂ at hxy
      change ⟪y, T.toCLM (B x)⟫_ℂ = ⟪y, B (T.toCLM x)⟫_ℂ
      rw [hxy]
      exact ContinuousLinearMap.adjoint_inner_left B (T.toCLM x) y
  rw [hSet]
  have hContInner := ContinuousLinearMapWOT.continuous_iff.mp (continuous_id : Continuous (id : WOT H → WOT H))
  refine isClosed_iInter fun x => isClosed_iInter fun y => ?_
  exact isClosed_eq (hContInner (B x) y) (hContInner x (ContinuousLinearMap.adjoint B y))

/-- The commutant `Set.centralizer S` is closed in WOT. -/
theorem isClosed_centralizer_wot (S : Set (H →L[ℂ] H)) :
    IsClosed (ContinuousLinearMapWOT.ofCLM '' Set.centralizer S) := by
  have hSet :
      ContinuousLinearMapWOT.ofCLM '' Set.centralizer S =
        ⋂ B ∈ S, {T : WOT H | T.toCLM * B = B * T.toCLM} := by
    ext T
    simp only [Set.mem_image, Set.mem_centralizer_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨A, hA, rfl⟩ B hB
      exact (hA B hB).symm
    · intro hT
      refine ⟨T.toCLM, fun B hB => (hT B hB).symm, rfl⟩
  rw [hSet]
  exact isClosed_biInter fun B _ => isClosed_commutant_single_wot B

/-- Any centralizer is equal to its WOT closure. -/
theorem wotClosure_centralizer_eq (S : Set (H →L[ℂ] H)) :
    wotClosure (Set.centralizer S) = Set.centralizer S := by
  unfold wotClosure
  rw [(isClosed_centralizer_wot S).closure_eq]
  ext A
  simp

/-- The WOT closure of any set `S` is contained in its double commutant `S''`. -/
theorem wotClosure_subset_bicommutant (S : Set (H →L[ℂ] H)) :
    wotClosure S ⊆ Set.centralizer (Set.centralizer S) := by
  intro T hT
  have hMono :
      closure (ContinuousLinearMapWOT.ofCLM '' S) ⊆
        closure (ContinuousLinearMapWOT.ofCLM '' Set.centralizer (Set.centralizer S)) :=
    closure_mono (Set.image_mono (subset_bicommutant S))
  have hCl :
      ContinuousLinearMapWOT.ofCLM T ∈
        ContinuousLinearMapWOT.ofCLM '' Set.centralizer (Set.centralizer S) := by
    rw [← (isClosed_centralizer_wot (Set.centralizer S)).closure_eq]
    exact hMono hT
  rcases hCl with ⟨A, hA, hEq⟩
  have hAT : A = T := by
    simpa using congrArg ContinuousLinearMapWOT.toCLM hEq
  exact hAT ▸ hA

end CompleteWOT

end TopologyAndWOT

section OneVectorCyclicProjection

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Cyclic orbit submodule `M x := {m x | m ∈ M}` for a unital `⋆`-subalgebra `M`. -/
def orbitSubmodule (M : StarSubalgebra ℂ (H →L[ℂ] H)) (x : H) : Submodule ℂ H where
  carrier := {y : H | ∃ m ∈ M, m x = y}
  add_mem' := by
    rintro _ _ ⟨m₁, hm₁, rfl⟩ ⟨m₂, hm₂, rfl⟩
    exact ⟨m₁ + m₂, M.add_mem hm₁ hm₂, rfl⟩
  zero_mem' := ⟨0, M.zero_mem, rfl⟩
  smul_mem' := by
    rintro c _ ⟨m, hm, rfl⟩
    exact ⟨c • m, M.smul_mem hm c, rfl⟩

/-- Closed cyclic subspace `closure (M x)` in `H`. -/
def closedOrbit (M : StarSubalgebra ℂ (H →L[ℂ] H)) (x : H) : Submodule ℂ H :=
  (orbitSubmodule M x).topologicalClosure

instance instCompleteClosedOrbit (M : StarSubalgebra ℂ (H →L[ℂ] H)) (x : H) :
    CompleteSpace (closedOrbit M x) :=
  (Submodule.isClosed_topologicalClosure (orbitSubmodule M x)).completeSpace_coe

theorem mem_closedOrbit_self (M : StarSubalgebra ℂ (H →L[ℂ] H)) (x : H) :
    x ∈ closedOrbit M x :=
  Submodule.le_topologicalClosure (orbitSubmodule M x) ⟨1, M.one_mem, rfl⟩

theorem mem_closedOrbit_apply (M : StarSubalgebra ℂ (H →L[ℂ] H)) (x : H)
    {m : H →L[ℂ] H} (hm : m ∈ M) {y : H} (hy : y ∈ closedOrbit M x) :
    m y ∈ closedOrbit M x := by
  have himg : m '' ((orbitSubmodule M x : Submodule ℂ H) : Set H) ⊆
      ((orbitSubmodule M x : Submodule ℂ H) : Set H) := by
    rintro _ ⟨_, ⟨n, hn, rfl⟩, rfl⟩
    exact ⟨m * n, M.mul_mem hm hn, rfl⟩
  change m y ∈ closure ((orbitSubmodule M x : Submodule ℂ H) : Set H)
  have hmem : m y ∈ m '' closure ((orbitSubmodule M x : Submodule ℂ H) : Set H) :=
    Set.mem_image_of_mem m hy
  exact closure_mono himg (image_closure_subset_closure_image m.continuous hmem)

/-- The orthogonal projection onto `closure (M x)` commutes with every `m ∈ M`. -/
theorem closedOrbit_starProjection_mem_centralizer
    (M : StarSubalgebra ℂ (H →L[ℂ] H)) (x : H) :
    (closedOrbit M x).starProjection ∈ Set.centralizer (M : Set (H →L[ℂ] H)) := by
  rw [Set.mem_centralizer_iff]
  intro m hm
  let K := closedOrbit M x
  let P := K.starProjection
  ext v
  refine ext_inner_left ℂ fun w => ?_
  change ⟪w, m (P v)⟫_ℂ = ⟪w, P (m v)⟫_ℂ
  have hLeft : P (m (P v)) = m (P v) :=
    Submodule.starProjection_eq_self_iff.mpr
      (mem_closedOrbit_apply M x hm (Submodule.starProjection_apply_mem K v))
  have hmStar : star m ∈ M := star_mem hm
  have hRight : P ((star m) (P w)) = (star m) (P w) :=
    Submodule.starProjection_eq_self_iff.mpr
      (mem_closedOrbit_apply M x hmStar (Submodule.starProjection_apply_mem K w))
  calc
    ⟪w, m (P v)⟫_ℂ
        = ⟪w, P (m (P v))⟫_ℂ := by rw [hLeft]
    _ = ⟪P w, m (P v)⟫_ℂ := by
          rw [← Submodule.inner_starProjection_left_eq_right K w (m (P v))]
    _ = ⟪ContinuousLinearMap.adjoint m (P w), P v⟫_ℂ := by
          exact (ContinuousLinearMap.adjoint_inner_left m (P v) (P w)).symm
    _ = ⟪(star m) (P w), P v⟫_ℂ := by
          rw [← ContinuousLinearMap.star_eq_adjoint]
    _ = ⟪P ((star m) (P w)), P v⟫_ℂ := by rw [hRight]
    _ = ⟪(star m) (P w), P (P v)⟫_ℂ := by
          rw [Submodule.inner_starProjection_left_eq_right K ((star m) (P w)) (P v)]
    _ = ⟪P ((star m) (P w)), v⟫_ℂ := by
          have hPP : P (P v) = P v :=
            Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem K v)
          rw [hPP]
          exact (Submodule.inner_starProjection_left_eq_right K ((star m) (P w)) v).symm
    _ = ⟪(star m) (P w), v⟫_ℂ := by rw [hRight]
    _ = ⟪ContinuousLinearMap.adjoint m (P w), v⟫_ℂ := by
          rw [ContinuousLinearMap.star_eq_adjoint]
    _ = ⟪P w, m v⟫_ℂ := by
          exact ContinuousLinearMap.adjoint_inner_left m v (P w)
    _ = ⟪w, P (m v)⟫_ℂ := by
          rw [Submodule.inner_starProjection_left_eq_right K w (m v)]

/-- Any operator `T ∈ M''` maps every vector `x` into `closure (M x)`. -/
theorem mem_closedOrbit_of_mem_bicommutant
    (M : StarSubalgebra ℂ (H →L[ℂ] H)) {T : H →L[ℂ] H}
    (hT : T ∈ Set.centralizer (Set.centralizer (M : Set (H →L[ℂ] H)))) (x : H) :
    T x ∈ closedOrbit M x := by
  let P := (closedOrbit M x).starProjection
  have hPM : P ∈ Set.centralizer (M : Set (H →L[ℂ] H)) :=
    closedOrbit_starProjection_mem_centralizer M x
  have hTP : P * T = T * P := (Set.mem_centralizer_iff.mp hT) P hPM
  have hPx : P x = x := Submodule.starProjection_eq_self_iff.mpr (mem_closedOrbit_self M x)
  have hEq : T x = P (T x) := by
    calc
      T x = T (P x) := by rw [hPx]
      _ = (T * P) x := rfl
      _ = (P * T) x := by rw [hTP]
      _ = P (T x) := rfl
  rw [hEq]
  exact Submodule.starProjection_apply_mem (closedOrbit M x) (T x)

end OneVectorCyclicProjection

section AmplificationAndMain

/-- Finite `L²` direct sum Hilbert space `Hⁿ`. -/
abbrev HilbPow (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] (n : ℕ) :=
  PiLp 2 (fun _ : Fin n => H)

section AmpOps

variable (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Coordinate inclusion `H →L[ℂ] HilbPow H n` into the `j`-th slot. -/
noncomputable def piCoordIncl (n : ℕ) (j : Fin n) : H →L[ℂ] HilbPow H n where
  toLinearMap :=
    { toFun := fun x => WithLp.toLp 2 (fun i => if i = j then x else 0)
      map_add' := fun x y => by
        ext i
        simp only [PiLp.add_apply]
        split_ifs <;> simp
      map_smul' := fun c x => by
        ext i
        simp only [PiLp.smul_apply, RingHom.id_apply]
        split_ifs <;> simp }
  cont := by
    have he := (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin n => H)).symm.continuous
    refine he.comp (continuous_pi fun i => ?_)
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      exact continuous_id
    · simp only [hij, ↓reduceIte]
      exact continuous_const

@[simp]
theorem piCoordIncl_apply (n : ℕ) (j : Fin n) (x : H) (i : Fin n) :
    piCoordIncl H n j x i = if i = j then x else 0 :=
  rfl

/-- Coordinate projection `HilbPow H n →L[ℂ] H` from the `i`-th slot. -/
noncomputable def piCoordProj (n : ℕ) (i : Fin n) : HilbPow H n →L[ℂ] H :=
  (ContinuousLinearMap.proj i).comp
    (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin n => H)).toContinuousLinearMap

@[simp]
theorem piCoordProj_apply (n : ℕ) (i : Fin n) (v : HilbPow H n) :
    piCoordProj H n i v = v i :=
  rfl

theorem sum_piCoordIncl_piCoordProj (n : ℕ) (v : HilbPow H n) :
    ∑ j : Fin n, piCoordIncl H n j (piCoordProj H n j v) = v := by
  ext i
  simp [piCoordIncl_apply, piCoordProj_apply]

/-- Componentwise bounded linear map `(H →L[ℂ] H) → (HilbPow H n →L[ℂ] HilbPow H n)`. -/
noncomputable def diagAmpCLM (n : ℕ) (A : H →L[ℂ] H) : HilbPow H n →L[ℂ] HilbPow H n :=
  let e := PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin n => H)
  (e.symm.toContinuousLinearMap).comp
    ((ContinuousLinearMap.pi fun i => A.comp (ContinuousLinearMap.proj i)).comp
      e.toContinuousLinearMap)

@[simp]
theorem diagAmpCLM_apply (n : ℕ) (A : H →L[ℂ] H) (v : HilbPow H n) (i : Fin n) :
    diagAmpCLM H n A v i = A (v i) :=
  rfl

/-- Diagonal amplification `⋆`-algebra homomorphism `A ↦ diag(A, ..., A)` on `Hⁿ`. -/
noncomputable def diagAmp [CompleteSpace H] (n : ℕ) :
    (H →L[ℂ] H) →⋆ₐ[ℂ] (HilbPow H n →L[ℂ] HilbPow H n) where
  toFun := diagAmpCLM H n
  map_one' := by ext v i; rfl
  map_mul' A B := by ext v i; rfl
  map_zero' := by ext v i; rfl
  map_add' A B := by ext v i; rfl
  commutes' c := by ext v i; rfl
  map_star' A := by
    refine ContinuousLinearMap.ext fun v => ext_inner_left ℂ fun u => ?_
    change ⟪u, diagAmpCLM H n (star A) v⟫_ℂ = ⟪u, (star (diagAmpCLM H n A)) v⟫_ℂ
    rw [ContinuousLinearMap.star_eq_adjoint (diagAmpCLM H n A),
      ContinuousLinearMap.adjoint_inner_right]
    simp only [PiLp.inner_apply, diagAmpCLM_apply, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right]

@[simp]
theorem diagAmp_apply [CompleteSpace H] (n : ℕ) (A : H →L[ℂ] H) (v : HilbPow H n) (i : Fin n) :
    diagAmp H n A v i = A (v i) :=
  rfl

theorem diagAmp_comp_piCoordIncl [CompleteSpace H] (n : ℕ) (A : H →L[ℂ] H) (j : Fin n) :
    (diagAmp H n A).comp (piCoordIncl H n j) = (piCoordIncl H n j).comp A := by
  ext x i
  simp only [ContinuousLinearMap.comp_apply, diagAmp_apply, piCoordIncl_apply]
  split_ifs <;> simp

theorem piCoordProj_comp_diagAmp [CompleteSpace H] (n : ℕ) (A : H →L[ℂ] H) (i : Fin n) :
    (piCoordProj H n i).comp (diagAmp H n A) = A.comp (piCoordProj H n i) := by
  ext v
  rfl

end AmpOps

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Amplification preserves membership in the double commutant: `T ∈ M'' → diag(T) ∈ (diag(M))''`. -/
theorem diagAmp_mem_bicommutant
    (M : StarSubalgebra ℂ (H →L[ℂ] H)) (n : ℕ) {T : H →L[ℂ] H}
    (hT : T ∈ Set.centralizer (Set.centralizer (M : Set (H →L[ℂ] H)))) :
    diagAmp H n T ∈
      Set.centralizer (Set.centralizer ((M.map (diagAmp H n) : StarSubalgebra ℂ _) : Set _)) := by
  rw [Set.mem_centralizer_iff]
  intro B hB
  have hEntryComm : ∀ i j : Fin n,
      (piCoordProj H n i).comp (B.comp (piCoordIncl H n j)) ∈
        Set.centralizer (M : Set (H →L[ℂ] H)) := by
    intro i j
    rw [Set.mem_centralizer_iff]
    intro m hm
    have hBm : diagAmp H n m * B = B * diagAmp H n m :=
      (Set.mem_centralizer_iff.mp hB) (diagAmp H n m) ⟨m, hm, rfl⟩
    ext x
    have h1 := congrArg (fun F => (piCoordProj H n i) (F ((piCoordIncl H n j) x))) hBm
    have h2 : (diagAmp H n m) ((piCoordIncl H n j) x) = (piCoordIncl H n j) (m x) :=
      congrArg (fun F => F x) (diagAmp_comp_piCoordIncl H n m j)
    simpa [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, diagAmp_apply,
      piCoordProj_apply, h2] using h1
  ext v i
  have hDecompV :
      B ((diagAmp H n T) v) =
        ∑ j : Fin n, B (piCoordIncl H n j (T (v j))) := by
    have hv := sum_piCoordIncl_piCoordProj H n ((diagAmp H n T) v)
    have hSum :
        ∑ j : Fin n, piCoordIncl H n j (T (v j)) = (diagAmp H n T) v := by
      simpa [piCoordProj_apply, diagAmp_apply] using hv
    rw [← hSum, map_sum]
  have hDecompB :
      B v = ∑ j : Fin n, B (piCoordIncl H n j (v j)) := by
    have hv := sum_piCoordIncl_piCoordProj H n v
    have hSum : ∑ j : Fin n, piCoordIncl H n j (v j) = v := by
      simpa [piCoordProj_apply] using hv
    conv_lhs => rw [← hSum, map_sum]
  change (B ((diagAmp H n T) v)) i = T ((B v) i)
  rw [hDecompV, hDecompB]
  change piCoordProj H n i (∑ j : Fin n, B (piCoordIncl H n j (T (v j)))) =
    T (piCoordProj H n i (∑ j : Fin n, B (piCoordIncl H n j (v j))))
  simp only [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hBij : (piCoordProj H n i).comp (B.comp (piCoordIncl H n j)) ∈
      Set.centralizer (M : Set (H →L[ℂ] H)) := hEntryComm i j
  have hTB : ((piCoordProj H n i).comp (B.comp (piCoordIncl H n j))) * T =
      T * ((piCoordProj H n i).comp (B.comp (piCoordIncl H n j))) :=
    (Set.mem_centralizer_iff.mp hT) _ hBij
  exact congrArg (fun F => F (v j)) hTB

/-- Every element of `M''` belongs to the SOT closure of `M`. -/
theorem bicommutant_subset_sotClosure (M : StarSubalgebra ℂ (H →L[ℂ] H)) :
    Set.centralizer (Set.centralizer (M : Set (H →L[ℂ] H))) ⊆ sotClosure (M : Set (H →L[ℂ] H)) := by
  intro T hT
  have hBasisZero :
      (𝓝 (0 : SOT H)).HasBasis
        (fun SV : Set H × ℝ => Finite SV.1 ∧ 0 < SV.2)
        fun SV => {f : SOT H | ∀ x ∈ SV.1, f x ∈ Metric.ball 0 SV.2} :=
    PointwiseConvergenceCLM.hasBasis_nhds_zero_of_basis Metric.nhds_basis_ball
  have hBasisT :
      (𝓝 (toSOT T)).HasBasis
        (fun SV : Set H × ℝ => Finite SV.1 ∧ 0 < SV.2)
        fun SV => {f : SOT H | ∀ x ∈ SV.1, f x - T x ∈ Metric.ball 0 SV.2} := by
    have hComap := hBasisZero.comap (fun f : SOT H => f + (-toSOT T))
    rw [nhds_translation_add_neg (toSOT T)] at hComap
    simpa [sub_eq_add_neg] using hComap
  change toSOT T ∈ closure ((toSOT (H := H)) '' (M : Set (H →L[ℂ] H)))
  rw [mem_closure_iff_nhds_basis hBasisT]
  rintro ⟨S, ε⟩ ⟨hSFin, hε⟩
  classical
  let _ : Finite S := hSFin
  let _ : Fintype S := Fintype.ofFinite S
  let n : ℕ := Fintype.card S
  let eFin : Fin n ≃ S := (Fintype.equivFin S).symm
  let xTuple : HilbPow H n := WithLp.toLp 2 (fun i => (eFin i : H))
  let Mn : StarSubalgebra ℂ (HilbPow H n →L[ℂ] HilbPow H n) := M.map (diagAmp H n)
  have hDiagMem : diagAmp H n T ∈ Set.centralizer (Set.centralizer (Mn : Set _)) :=
    diagAmp_mem_bicommutant M n hT
  have hInClosed : diagAmp H n T xTuple ∈ closedOrbit Mn xTuple :=
    mem_closedOrbit_of_mem_bicommutant Mn hDiagMem xTuple
  change diagAmp H n T xTuple ∈ closure ((orbitSubmodule Mn xTuple : Submodule ℂ _) : Set _)
    at hInClosed
  rw [Metric.mem_closure_iff] at hInClosed
  rcases hInClosed ε hε with ⟨y, ⟨mAmp, ⟨m, hm, rfl⟩, rfl⟩, hyDist⟩
  refine ⟨toSOT m, Set.mem_image_of_mem _ hm, ?_⟩
  intro x hxS
  let i : Fin n := eFin.symm ⟨x, hxS⟩
  have hxi : (eFin i : H) = x := by
    simp [i]
  rw [Metric.mem_ball, dist_zero_right]
  have hNormCoord :
      ‖m x - T x‖ = ‖(diagAmp H n T xTuple - diagAmp H n m xTuple) i‖ := by
    simp [diagAmp_apply, xTuple, hxi, norm_sub_rev]
  calc
    ‖(toSOT m) x - T x‖ = ‖m x - T x‖ := rfl
    _ = ‖(diagAmp H n T xTuple - diagAmp H n m xTuple) i‖ := hNormCoord
    _ ≤ ‖diagAmp H n T xTuple - diagAmp H n m xTuple‖ := PiLp.norm_apply_le _ i
    _ = dist (diagAmp H n T xTuple) (diagAmp H n m xTuple) := (dist_eq_norm _ _).symm
    _ < ε := hyDist

/-- **von Neumann Double Commutant Theorem (SOT form):** `M'' = cl_SOT(M)`. -/
theorem bicommutant_eq_sotClosure (M : StarSubalgebra ℂ (H →L[ℂ] H)) :
    Set.centralizer (Set.centralizer (M : Set (H →L[ℂ] H))) = sotClosure (M : Set (H →L[ℂ] H)) := by
  refine Set.Subset.antisymm (bicommutant_subset_sotClosure M) ?_
  exact (sotClosure_subset_wotClosure (M : Set (H →L[ℂ] H))).trans
    (wotClosure_subset_bicommutant (M : Set (H →L[ℂ] H)))

/-- **von Neumann Double Commutant Theorem (WOT form):** `M'' = cl_WOT(M)`. -/
theorem bicommutant_eq_wotClosure (M : StarSubalgebra ℂ (H →L[ℂ] H)) :
    Set.centralizer (Set.centralizer (M : Set (H →L[ℂ] H))) = wotClosure (M : Set (H →L[ℂ] H)) := by
  refine Set.Subset.antisymm ?_ (wotClosure_subset_bicommutant (M : Set (H →L[ℂ] H)))
  exact (bicommutant_subset_sotClosure M).trans
    (sotClosure_subset_wotClosure (M : Set (H →L[ℂ] H)))

/-- **Coincidence of SOT and WOT closures:** `cl_SOT(M) = cl_WOT(M)` for every unital
`⋆`-subalgebra `M ⊆ B(H)`. -/
theorem sotClosure_eq_wotClosure (M : StarSubalgebra ℂ (H →L[ℂ] H)) :
    sotClosure (M : Set (H →L[ℂ] H)) = wotClosure (M : Set (H →L[ℂ] H)) := by
  rw [← bicommutant_eq_sotClosure M, ← bicommutant_eq_wotClosure M]

/-- Equivalence between `M'' = M` and SOT-closedness for a unital `⋆`-subalgebra `M`. -/
theorem bicommutant_eq_self_iff_isClosed_sot (M : StarSubalgebra ℂ (H →L[ℂ] H)) :
    Set.centralizer (Set.centralizer (M : Set (H →L[ℂ] H))) = M ↔
      IsClosed ((toSOT (H := H)) '' (M : Set (H →L[ℂ] H))) := by
  rw [bicommutant_eq_sotClosure M]
  constructor
  · intro hEq
    have hPre :
        closure ((toSOT (H := H)) '' (M : Set (H →L[ℂ] H))) =
          (toSOT (H := H)) '' (M : Set (H →L[ℂ] H)) := by
      ext f
      have hf := congrArg (fun S => (toSOT (H := H)).symm f ∈ S) hEq
      have hL : (toSOT (H := H)).symm f ∈ sotClosure (M : Set (H →L[ℂ] H)) ↔
          f ∈ closure ((toSOT (H := H)) '' (M : Set (H →L[ℂ] H))) := by
        simp [sotClosure]
      have hR : (toSOT (H := H)).symm f ∈ (M : Set (H →L[ℂ] H)) ↔
          f ∈ (toSOT (H := H)) '' (M : Set (H →L[ℂ] H)) := by
        constructor
        · intro hm
          exact ⟨(toSOT (H := H)).symm f, hm, (toSOT (H := H)).apply_symm_apply f⟩
        · rintro ⟨x, hx, rfl⟩
          simpa using hx
      rw [hL, hR] at hf
      exact eq_iff_iff.mp hf
    exact closure_eq_iff_isClosed.mp hPre
  · intro hClosed
    unfold sotClosure
    rw [hClosed.closure_eq]
    ext A
    simp

/-- Equivalence between `M'' = M` and WOT-closedness for a unital `⋆`-subalgebra `M`. -/
theorem bicommutant_eq_self_iff_isClosed_wot (M : StarSubalgebra ℂ (H →L[ℂ] H)) :
    Set.centralizer (Set.centralizer (M : Set (H →L[ℂ] H))) = M ↔
      IsClosed (ContinuousLinearMapWOT.ofCLM '' (M : Set (H →L[ℂ] H))) := by
  rw [bicommutant_eq_wotClosure M]
  constructor
  · intro hEq
    have hPre :
        closure (ContinuousLinearMapWOT.ofCLM '' (M : Set (H →L[ℂ] H))) =
          ContinuousLinearMapWOT.ofCLM '' (M : Set (H →L[ℂ] H)) := by
      ext f
      have hf := congrArg (fun S => f.toCLM ∈ S) hEq
      have hL : f.toCLM ∈ wotClosure (M : Set (H →L[ℂ] H)) ↔
          f ∈ closure (ContinuousLinearMapWOT.ofCLM '' (M : Set (H →L[ℂ] H))) := by
        simp [wotClosure]
      have hR : f.toCLM ∈ (M : Set (H →L[ℂ] H)) ↔
          f ∈ ContinuousLinearMapWOT.ofCLM '' (M : Set (H →L[ℂ] H)) := by
        constructor
        · intro hm
          exact ⟨f.toCLM, hm, rfl⟩
        · rintro ⟨x, hx, rfl⟩
          exact hx
      rw [hL, hR] at hf
      exact eq_iff_iff.mp hf
    exact closure_eq_iff_isClosed.mp hPre
  · intro hClosed
    unfold wotClosure
    rw [hClosed.closure_eq]
    ext A
    simp

/-- Construct a `VonNeumannAlgebra H` from any WOT-closed unital `⋆`-subalgebra `M`. -/
def ofIsClosedWOT (M : StarSubalgebra ℂ (H →L[ℂ] H))
    (hClosed : IsClosed (ContinuousLinearMapWOT.ofCLM '' (M : Set (H →L[ℂ] H)))) :
    VonNeumannAlgebra H where
  __ := M
  centralizer_centralizer' := (bicommutant_eq_self_iff_isClosed_wot M).mpr hClosed

end AmplificationAndMain

end InfoGeometry.Analysis.VonNeumannBicommutant
