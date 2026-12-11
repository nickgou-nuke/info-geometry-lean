/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import InfoGeometry.CausalFermion.FiniteComplexKernel

set_option autoImplicit false

/-!
# CFS spin spaces

For a self-adjoint operator, the CFS spin space is its actual range and the
induced form is the ambient Hilbert pairing with the operator inserted.  This
owner formalizes the range carrier and nondegeneracy of that generally
indefinite Hermitian form.  It keeps the positive ambient Hilbert inner product
separate from the induced spin form.
-/

noncomputable section

namespace InfoGeometry.CausalFermion

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E]

/-- The CFS-style spin carrier associated to an operator: its actual range. -/
def finiteSpinSpace (A : E →L[ℂ] E) : Submodule ℂ E :=
  LinearMap.range A.toLinearMap

/-- The induced spin pairing `-⟪u, A v⟫`, restricted to the actual range of `A`.
This form is not asserted to be positive. -/
def finiteSpinPairing (A : E →L[ℂ] E)
    (u v : finiteSpinSpace A) : ℂ :=
  -⟪(u : E), A (v : E)⟫_ℂ

/-- Self-adjointness makes the induced spin pairing Hermitian. -/
theorem finiteSpinPairing_hermitian (A : E →L[ℂ] E)
    (hA : IsSelfAdjoint A) (u v : finiteSpinSpace A) :
    star (finiteSpinPairing A u v) = finiteSpinPairing A v u := by
  have hstar : A.adjoint = A := by
    simpa only [ContinuousLinearMap.star_eq_adjoint] using hA.star_eq
  simp only [finiteSpinPairing, Complex.star_def, map_neg, inner_conj_symm]
  congr 1
  calc
    ⟪A (v : E), (u : E)⟫_ℂ = ⟪(v : E), A.adjoint (u : E)⟫_ℂ :=
      (ContinuousLinearMap.adjoint_inner_right A (v : E) (u : E)).symm
    _ = ⟪(v : E), A (u : E)⟫_ℂ := by rw [hstar]

/-- The CFS spin pairing is nondegenerate on the actual range of a
self-adjoint operator.  The proof uses the positive ambient Hilbert norm; the
induced form itself may be indefinite. -/
theorem finiteSpinPairing_nondegenerate (A : E →L[ℂ] E)
    (hA : IsSelfAdjoint A) (u : finiteSpinSpace A)
    (hu : ∀ v : finiteSpinSpace A, finiteSpinPairing A u v = 0) :
    u = 0 := by
  have hstar : A.adjoint = A := by
    simpa only [ContinuousLinearMap.star_eq_adjoint] using hA.star_eq
  have hAu_mem : A (u : E) ∈ finiteSpinSpace A :=
    LinearMap.mem_range.mpr ⟨(u : E), rfl⟩
  have hzero := hu ⟨A (u : E), hAu_mem⟩
  change -⟪(u : E), A (A (u : E))⟫_ℂ = 0 at hzero
  have hAu_norm : ⟪A (u : E), A (u : E)⟫_ℂ = 0 := by
    have hpair : ⟪(u : E), A (A (u : E))⟫_ℂ =
        ⟪A (u : E), A (u : E)⟫_ℂ := by
      calc
        ⟪(u : E), A (A (u : E))⟫_ℂ =
            ⟪(u : E), A.adjoint (A (u : E))⟫_ℂ := by rw [hstar]
        _ = ⟪A (u : E), A (u : E)⟫_ℂ :=
          ContinuousLinearMap.adjoint_inner_right A (u : E) (A (u : E))
    rw [← hpair]
    exact neg_eq_zero.mp hzero
  have hAu : A (u : E) = 0 := inner_self_eq_zero.mp hAu_norm
  obtain ⟨w, hw⟩ := (LinearMap.mem_range.mp u.2)
  have hw' : A w = (u : E) := by simpa using hw
  have huu : ⟪(u : E), (u : E)⟫_ℂ = 0 := by
    calc
      ⟪(u : E), (u : E)⟫_ℂ = ⟪A w, (u : E)⟫_ℂ := by rw [← hw']
      _ = ⟪w, A.adjoint (u : E)⟫_ℂ :=
        (ContinuousLinearMap.adjoint_inner_right A w (u : E)).symm
      _ = ⟪w, A (u : E)⟫_ℂ := by rw [hstar]
      _ = 0 := by rw [hAu, inner_zero_right]
  apply Subtype.ext
  exact inner_self_eq_zero.mp huu

/-! ### Matrix and evaluation-map specialization -/

/-- The continuous Hilbert-space operator associated to a finite complex
matrix, acting on Mathlib's native Euclidean carrier. -/
def finiteMatrixOperator {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι :=
  A.toEuclideanLin.toContinuousLinearMap

/-- The actual range spin space of a finite complex matrix on its Euclidean
carrier. -/
def finiteMatrixSpinSpace {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) : Submodule ℂ (EuclideanSpace ℂ ι) :=
  finiteSpinSpace (finiteMatrixOperator A)

/-- The induced finite-matrix spin pairing, retaining the operator in its
original order. -/
def finiteMatrixSpinPairing {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (u v : finiteMatrixSpinSpace A) : ℂ :=
  finiteSpinPairing (finiteMatrixOperator A) u v

/-- A Hermitian matrix gives a self-adjoint continuous operator on the native
Euclidean carrier. -/
theorem finiteMatrixOperator_isSelfAdjoint {ι : Type*} [Fintype ι]
    [DecidableEq ι] (A : Matrix ι ι ℂ) (hA : A.IsHermitian) :
    IsSelfAdjoint (finiteMatrixOperator A) := by
  unfold finiteMatrixOperator
  rw [ContinuousLinearMap.isSelfAdjoint_iff']
  have hAdj : A.toEuclideanLin.toContinuousLinearMap.adjoint =
      (Matrix.conjTranspose A).toEuclideanLin.toContinuousLinearMap := by
    ext x i
    have hM := Matrix.toEuclideanLin_conjTranspose_eq_adjoint A
    change (A.toEuclideanLin.toContinuousLinearMap.adjoint x).ofLp i =
      ((Matrix.conjTranspose A).toEuclideanLin x).ofLp i
    rw [hM]
    rfl
  rw [hAdj, hA.eq]

/-- Finite-dimensional matrix ranges admit the ambient Hilbert orthogonal
projection required by the compressed CFS kernel. -/
instance finiteMatrixSpinSpace_completeSpace
    {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) :
    CompleteSpace (finiteMatrixSpinSpace A) :=
  FiniteDimensional.complete ℂ (finiteMatrixSpinSpace A)

instance finiteMatrixSpinSpace_hasOrthogonalProjection
    {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) :
    (finiteMatrixSpinSpace A).HasOrthogonalProjection :=
  Submodule.HasOrthogonalProjection.ofCompleteSpace (finiteMatrixSpinSpace A)

/-- The CFS spin pairing induced by a finite Hermitian matrix is Hermitian. -/
theorem finiteMatrixSpinPairing_hermitian {ι : Type*} [Fintype ι]
    [DecidableEq ι] (A : Matrix ι ι ℂ) (hA : A.IsHermitian)
    (u v : finiteMatrixSpinSpace A) :
    star (finiteMatrixSpinPairing A u v) = finiteMatrixSpinPairing A v u := by
  exact finiteSpinPairing_hermitian (finiteMatrixOperator A)
    (finiteMatrixOperator_isSelfAdjoint A hA) u v

/-- The finite-matrix CFS spin pairing is nondegenerate on the actual matrix
range. -/
theorem finiteMatrixSpinPairing_nondegenerate {ι : Type*} [Fintype ι]
    [DecidableEq ι] (A : Matrix ι ι ℂ) (hA : A.IsHermitian)
    (u : finiteMatrixSpinSpace A)
    (hu : ∀ v : finiteMatrixSpinSpace A, finiteMatrixSpinPairing A u v = 0) :
    u = 0 := by
  exact finiteSpinPairing_nondegenerate (finiteMatrixOperator A)
    (finiteMatrixOperator_isSelfAdjoint A hA) u hu

/-- The range-compressed two-point kernel: apply the second operator and then
orthogonally project, in the ambient positive Hilbert structure, onto the
first operator's actual range. The projection-existence hypothesis is
explicit; it is automatic for finite-dimensional ranges. -/
noncomputable def finiteProjectedKernel (A B : E →L[ℂ] E)
    [ (finiteSpinSpace A).HasOrthogonalProjection ] :
    finiteSpinSpace B →L[ℂ] finiteSpinSpace A :=
  ((finiteSpinSpace A).starProjection.comp B).codRestrict
      (finiteSpinSpace A)
      (fun x => Submodule.starProjection_apply_mem (finiteSpinSpace A) (B x)) |>.comp
    (finiteSpinSpace B).subtypeL

/-- The projected kernel is the ambient orthogonal projection formula on
representatives. -/
theorem finiteProjectedKernel_apply (A B : E →L[ℂ] E)
    [ (finiteSpinSpace A).HasOrthogonalProjection ]
    (v : finiteSpinSpace B) :
    (finiteProjectedKernel A B v : E) =
      (finiteSpinSpace A).starProjection (B (v : E)) := by
  rfl

/-- The ambient orthogonal projection fixes every vector in the CFS spin
space. -/
theorem finiteSpinProjection_fixes_range (A : E →L[ℂ] E)
    [ (finiteSpinSpace A).HasOrthogonalProjection ] (u : finiteSpinSpace A) :
    (finiteSpinSpace A).starProjection (u : E) = (u : E) := by
  exact Submodule.starProjection_eq_self_iff.mpr u.2

/-- Projection can be removed from the first slot when the second argument
lies in the projected subspace. -/
theorem finiteSpinProjection_inner_left (A : E →L[ℂ] E)
    [ (finiteSpinSpace A).HasOrthogonalProjection] (x : E)
    (y : finiteSpinSpace A) :
    ⟪(finiteSpinSpace A).starProjection x, (y : E)⟫_ℂ =
      ⟪x, (y : E)⟫_ℂ := by
  have hz := Submodule.starProjection_inner_eq_zero
    (K := finiteSpinSpace A) x (y : E) y.2
  rw [inner_sub_left] at hz
  exact (sub_eq_zero.mp hz).symm

/-- Projection can be removed from the second slot when the first argument
lies in the projected subspace. -/
theorem finiteSpinProjection_inner_right (A : E →L[ℂ] E)
    [ (finiteSpinSpace A).HasOrthogonalProjection] (x : finiteSpinSpace A)
    (y : E) :
    ⟪(x : E), (finiteSpinSpace A).starProjection y⟫_ℂ =
      ⟪(x : E), y⟫_ℂ := by
  have hz := Submodule.starProjection_inner_eq_zero
    (K := finiteSpinSpace A) y (x : E) x.2
  have hz' : ⟪(x : E), y - (finiteSpinSpace A).starProjection y⟫_ℂ = 0 :=
    inner_eq_zero_symm.mp hz
  rw [inner_sub_right] at hz'
  exact (sub_eq_zero.mp hz').symm

/-- At coincident endpoints, the compressed kernel acts as the local operator
on the range carrier. -/
theorem finiteProjectedKernel_self_apply (A : E →L[ℂ] E)
    [ (finiteSpinSpace A).HasOrthogonalProjection ] (u : finiteSpinSpace A) :
    finiteProjectedKernel A A u = ⟨A (u : E), LinearMap.mem_range.mpr ⟨(u : E), rfl⟩⟩ := by
  apply Subtype.ext
  rw [finiteProjectedKernel_apply]
  have hmem : A (u : E) ∈ finiteSpinSpace A := by
    change A (u : E) ∈ LinearMap.range A.toLinearMap
    exact ⟨(u : E), rfl⟩
  exact Submodule.starProjection_eq_self_iff.mpr hmem

/-! ### Intrinsic closed chain on the range carrier -/

/-- The intrinsic finite-spin closed chain based at the `A` endpoint.  It is
the composition of the two range-compressed kernels, with the rightmost
endpoint map acting first. -/
def finiteSpinClosedChain (A B : E →L[ℂ] E)
    [ (finiteSpinSpace A).HasOrthogonalProjection ]
    [ (finiteSpinSpace B).HasOrthogonalProjection ] :
    finiteSpinSpace A →L[ℂ] finiteSpinSpace A :=
  (finiteProjectedKernel A B).comp (finiteProjectedKernel B A)

/-- On representatives, the intrinsic closed chain is the ordered projected
composition `π_A B π_B A`. -/
theorem finiteSpinClosedChain_apply (A B : E →L[ℂ] E)
    [ (finiteSpinSpace A).HasOrthogonalProjection ]
    [ (finiteSpinSpace B).HasOrthogonalProjection ]
    (u : finiteSpinSpace A) :
    (finiteSpinClosedChain A B u : E) =
      (finiteSpinSpace A).starProjection
        (B ((finiteSpinSpace B).starProjection (A (u : E)))) := by
  rw [finiteSpinClosedChain, ContinuousLinearMap.comp_apply]
  rw [finiteProjectedKernel_apply, finiteProjectedKernel_apply]

/-- If `B` is self-adjoint, it annihilates the component orthogonal to its
range.  Thus applying `B` after projection onto its range is equivalent to
applying `B` directly. -/
theorem selfAdjoint_apply_starProjection_range (B : E →L[ℂ] E)
    (hB : IsSelfAdjoint B)
    [ (finiteSpinSpace B).HasOrthogonalProjection ] (x : E) :
    B ((finiteSpinSpace B).starProjection x) = B x := by
  have hBstar : B.adjoint = B := by
    simpa only [ContinuousLinearMap.star_eq_adjoint] using hB.star_eq
  let z : E := x - (finiteSpinSpace B).starProjection x
  have hB2mem : B (B z) ∈ finiteSpinSpace B :=
    LinearMap.mem_range.mpr ⟨B z, rfl⟩
  have horth : ⟪z, B (B z)⟫_ℂ = 0 := by
    simpa [z] using
      (finiteSpinSpace B).starProjection_inner_eq_zero x (B (B z)) hB2mem
  have hnorm : ⟪B z, B z⟫_ℂ = 0 := by
    calc
      ⟪B z, B z⟫_ℂ = ⟪z, B.adjoint (B z)⟫_ℂ :=
        (ContinuousLinearMap.adjoint_inner_right B z (B z)).symm
      _ = ⟪z, B (B z)⟫_ℂ := by rw [hBstar]
      _ = 0 := horth
  have hz : B z = 0 := inner_self_eq_zero.mp hnorm
  calc
    B ((finiteSpinSpace B).starProjection x) =
        B ((finiteSpinSpace B).starProjection x + z) := by
      rw [B.map_add, hz, add_zero]
    _ = B x := by congr 1; simp [z]

/-- For a self-adjoint second endpoint, the intrinsic closed chain based at
`A` simplifies to `π_A B A`. -/
theorem finiteSpinClosedChain_apply_of_selfAdjoint (A B : E →L[ℂ] E)
    (hB : IsSelfAdjoint B)
    [ (finiteSpinSpace A).HasOrthogonalProjection ]
    [ (finiteSpinSpace B).HasOrthogonalProjection ]
    (u : finiteSpinSpace A) :
    (finiteSpinClosedChain A B u : E) =
      (finiteSpinSpace A).starProjection (B (A (u : E))) := by
  rw [finiteSpinClosedChain_apply]
  rw [selfAdjoint_apply_starProjection_range B hB]

/-! ### Endpoint adjointness -/

/-- The two range-compressed kernels are adjoint with respect to the induced
indefinite spin pairings. This is the endpoint compatibility of the CFS
projection kernel; ambient projection uses the positive Hilbert structure. -/
theorem finiteProjectedKernel_pairing_adjoint (A B : E →L[ℂ] E)
    (hB : IsSelfAdjoint B)
    [ (finiteSpinSpace A).HasOrthogonalProjection ]
    [ (finiteSpinSpace B).HasOrthogonalProjection ]
    (u : finiteSpinSpace B) (v : finiteSpinSpace A) :
    finiteSpinPairing A (finiteProjectedKernel A B u) v =
      finiteSpinPairing B u (finiteProjectedKernel B A v) := by
  have hBstar : B.adjoint = B := by
    simpa only [ContinuousLinearMap.star_eq_adjoint] using hB.star_eq
  have hBu_mem : B (u : E) ∈ finiteSpinSpace B :=
    LinearMap.mem_range.mpr ⟨(u : E), rfl⟩
  have hAv_mem : A (v : E) ∈ finiteSpinSpace A :=
    LinearMap.mem_range.mpr ⟨(v : E), rfl⟩
  change -⟪(finiteSpinSpace A).starProjection (B (u : E)),
      A (v : E)⟫_ℂ =
    -⟪(u : E), B ((finiteSpinSpace B).starProjection (A (v : E)))⟫_ℂ
  calc
    _ = -⟪B (u : E), A (v : E)⟫_ℂ := by
      congr 1
      exact finiteSpinProjection_inner_left A (B (u : E)) ⟨A (v : E), hAv_mem⟩
    _ = -⟪B (u : E), (finiteSpinSpace B).starProjection (A (v : E))⟫_ℂ := by
      congr 1
      exact (finiteSpinProjection_inner_right B ⟨B (u : E), hBu_mem⟩
        (A (v : E))).symm
    _ = -⟪(u : E), B ((finiteSpinSpace B).starProjection (A (v : E)))⟫_ℂ := by
      congr 1
      calc
        ⟪B (u : E), (finiteSpinSpace B).starProjection (A (v : E))⟫_ℂ =
            ⟪(u : E), B.adjoint ((finiteSpinSpace B).starProjection (A (v : E)))⟫_ℂ :=
          (ContinuousLinearMap.adjoint_inner_right B (u : E)
            ((finiteSpinSpace B).starProjection (A (v : E)))).symm
        _ = ⟪(u : E), B ((finiteSpinSpace B).starProjection (A (v : E)))⟫_ℂ := by
          rw [hBstar]

/-! ### Finite-matrix and evaluation-kernel specialization -/

/-- The ambient-Hilbert projected kernel between the actual ranges of two
finite matrix operators. -/
noncomputable def finiteMatrixProjectedKernel {ι : Type*} [Fintype ι]
    [DecidableEq ι] (A B : Matrix ι ι ℂ) :
    finiteMatrixSpinSpace B →L[ℂ] finiteMatrixSpinSpace A :=
  finiteProjectedKernel (finiteMatrixOperator A) (finiteMatrixOperator B)

/-- The finite-matrix projected kernels are adjoint for the induced spin
pairings when the second matrix is Hermitian. -/
theorem finiteMatrixProjectedKernel_pairing_adjoint {ι : Type*} [Fintype ι]
    [DecidableEq ι] (A B : Matrix ι ι ℂ) (hB : B.IsHermitian)
    (u : finiteMatrixSpinSpace B) (v : finiteMatrixSpinSpace A) :
    finiteMatrixSpinPairing A (finiteMatrixProjectedKernel A B u) v =
      finiteMatrixSpinPairing B u (finiteMatrixProjectedKernel B A v) := by
  exact finiteProjectedKernel_pairing_adjoint (finiteMatrixOperator A)
    (finiteMatrixOperator B) (finiteMatrixOperator_isSelfAdjoint B hB) u v

/-- The finite CFS spin space associated to an evaluation map, using the
actual local-correlation matrix as its operator. -/
def finiteEvaluationSpinSpace {S H : Type*} [Fintype S] [DecidableEq S]
    [Fintype H] [DecidableEq H] (η : Matrix S S ℂ) (E : Matrix S H ℂ) :=
  finiteMatrixSpinSpace (complexLocalCorrelation η E)

/-- For a Hermitian spin form, the induced pairing on the range of a finite
local-correlation operator is nondegenerate. -/
theorem complexLocalCorrelation_spinPairing_nondegenerate
    {S H : Type*} [Fintype S] [DecidableEq S] [Fintype H] [DecidableEq H]
    (η : Matrix S S ℂ) (E : Matrix S H ℂ) (hη : η.IsHermitian)
    (u : finiteEvaluationSpinSpace η E)
    (hu : ∀ v : finiteEvaluationSpinSpace η E,
      finiteMatrixSpinPairing (complexLocalCorrelation η E) u v = 0) :
    u = 0 := by
  exact finiteMatrixSpinPairing_nondegenerate (complexLocalCorrelation η E)
    (complexLocalCorrelation_isHermitian η E hη) u hu

/-- The range-compressed finite CFS two-point kernel between local-correlation
spin spaces, defined by ambient Hilbert projection and restriction. -/
noncomputable def finiteEvaluationProjectedKernel
    {S H : Type*} [Fintype S] [DecidableEq S] [Fintype H] [DecidableEq H]
    (η : Matrix S S ℂ) (E F : Matrix S H ℂ) :
    finiteEvaluationSpinSpace η F →L[ℂ] finiteEvaluationSpinSpace η E :=
  finiteMatrixProjectedKernel (complexLocalCorrelation η E)
    (complexLocalCorrelation η F)

/-- The finite intrinsic closed chain based at `E`, acting on the actual
range of its local-correlation matrix on the state carrier `H`. -/
noncomputable def finiteEvaluationClosedChain
    {S H : Type*} [Fintype S] [DecidableEq S] [Fintype H] [DecidableEq H]
    (η : Matrix S S ℂ) (E F : Matrix S H ℂ) :
    finiteEvaluationSpinSpace η E →L[ℂ] finiteEvaluationSpinSpace η E :=
  finiteSpinClosedChain (finiteMatrixOperator (complexLocalCorrelation η E))
    (finiteMatrixOperator (complexLocalCorrelation η F))

/-- On representatives, the finite evaluation closed chain is the ordered
ambient projection formula on the `H` carrier. -/
theorem finiteEvaluationClosedChain_apply
    {S H : Type*} [Fintype S] [DecidableEq S] [Fintype H] [DecidableEq H]
    (η : Matrix S S ℂ) (E F : Matrix S H ℂ)
    (u : finiteEvaluationSpinSpace η E) :
    (finiteEvaluationClosedChain η E F u : EuclideanSpace ℂ H) =
      (finiteEvaluationSpinSpace η E).starProjection
        (finiteMatrixOperator (complexLocalCorrelation η F)
          ((finiteEvaluationSpinSpace η F).starProjection
            ((finiteMatrixOperator (complexLocalCorrelation η E)) (u : _)))) := by
  exact finiteSpinClosedChain_apply
    (finiteMatrixOperator (complexLocalCorrelation η E))
    (finiteMatrixOperator (complexLocalCorrelation η F)) u

/-- If the spin form is Hermitian, then both local-correlation operators are
self-adjoint and the intrinsic closed chain simplifies to `π_E x_F x_E` on
the actual range carrier. -/
theorem finiteEvaluationClosedChain_apply_of_hermitian_form
    {S H : Type*} [Fintype S] [DecidableEq S] [Fintype H] [DecidableEq H]
    (η : Matrix S S ℂ) (E F : Matrix S H ℂ) (hη : η.IsHermitian)
    (u : finiteEvaluationSpinSpace η E) :
    (finiteEvaluationClosedChain η E F u : EuclideanSpace ℂ H) =
      (finiteEvaluationSpinSpace η E).starProjection
        (finiteMatrixOperator (complexLocalCorrelation η F)
          ((finiteMatrixOperator (complexLocalCorrelation η E)) (u : _))) := by
  exact finiteSpinClosedChain_apply_of_selfAdjoint
    (finiteMatrixOperator (complexLocalCorrelation η E))
    (finiteMatrixOperator (complexLocalCorrelation η F))
    (finiteMatrixOperator_isSelfAdjoint (complexLocalCorrelation η F)
      (complexLocalCorrelation_isHermitian η F hη)) u

/-- The finite evaluation kernel satisfies the endpoint pairing-adjoint law
when the second local-correlation operator is Hermitian. -/
theorem finiteEvaluationProjectedKernel_pairing_adjoint
    {S H : Type*} [Fintype S] [DecidableEq S] [Fintype H] [DecidableEq H]
    (η : Matrix S S ℂ) (E F : Matrix S H ℂ)
    (hF : (complexLocalCorrelation η F).IsHermitian)
    (u : finiteEvaluationSpinSpace η F) (v : finiteEvaluationSpinSpace η E) :
    finiteMatrixSpinPairing (complexLocalCorrelation η E)
        (finiteEvaluationProjectedKernel η E F u) v =
      finiteMatrixSpinPairing (complexLocalCorrelation η F)
        u (finiteEvaluationProjectedKernel η F E v) := by
  exact finiteMatrixProjectedKernel_pairing_adjoint
    (complexLocalCorrelation η E) (complexLocalCorrelation η F)
    hF u v

/-- A Hermitian spin form supplies the second-endpoint Hermiticity needed by
the finite evaluation-kernel pairing-adjoint law. -/
theorem finiteEvaluationProjectedKernel_pairing_adjoint_of_hermitian_form
    {S H : Type*} [Fintype S] [DecidableEq S] [Fintype H] [DecidableEq H]
    (η : Matrix S S ℂ) (E F : Matrix S H ℂ) (hη : η.IsHermitian)
    (u : finiteEvaluationSpinSpace η F) (v : finiteEvaluationSpinSpace η E) :
    finiteMatrixSpinPairing (complexLocalCorrelation η E)
        (finiteEvaluationProjectedKernel η E F u) v =
      finiteMatrixSpinPairing (complexLocalCorrelation η F)
        u (finiteEvaluationProjectedKernel η F E v) := by
  exact finiteEvaluationProjectedKernel_pairing_adjoint η E F
    (complexLocalCorrelation_isHermitian η F hη) u v

end InfoGeometry.CausalFermion
