/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Clifford.WeylMoyalSuperGrassmannian
import InfoGeometry.Canonical.MoyalStarProductQuantumTorusMoritaCapstone
import InfoGeometry.SuperGrassmannian.OrthosymplecticSupermatrixBerezinian
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Complex.RealDeriv

set_option autoImplicit false

/-!
# Quantized Super-Grassmannian Seam Bridge (Option 4B)

Closes the quantized super-Grassmannian seam across:
1. `InfoGeometry.Clifford.WeylMoyalSuperGrassmannian` (4D affine symplectic Poisson bracket and
   parameter-scaled `starCommutator`),
2. `InfoGeometry.Canonical.MoyalQuantumTorus` (constructive `ℤ²` Moyal cocycle, twisted Fourier
   mode algebra on `𝕋²`, `θ = 0` classical limit, and `SL(2, ℤ)` Morita T-duality), and
3. `InfoGeometry.SuperGrassmannian.OrthosymplecticSupermatrixBerezinian` (finite-dimensional
   `(2n | 2b)` `OSpMat` superalgebra, `supertrace`, `berezinianRatio`, and `embedNambu`).

## Architectural Resolution (Option 4B)
Rather than fabricating an unassociative finite-matrix Berezin–Toeplitz truncation of
`Gr(p|q)`, this module:
- establishes the exact 4D phase-space symplectic alignment (`symplecticMatrix` ↔ `ospSympForm 2`)
  and `ℏ = 0` / first-order symplectic correspondence for `starCommutator` and
  `affinePoissonBracket`,
- constructs the associative twisted Fourier multiplication on `ℂ × FourierMode` governed by
  `moyalCocycle` and proves its `θ = 0` classical commutative limit and first-order commutator
  derivative,
- pairs the twisted `𝕋²` Fourier sector with classical even `OSpMat` body/Berezinian invariants,
- proves the **Finite-Matrix CCR No-Go / Trace Obstruction Theorem** over arbitrary
  characteristic-zero fields `K` and specifically over `OSpMat n b ℝ`, proving rigorously why
  canonical CCR `[A, B] = c • 1` (`c ≠ 0`) cannot live inside finite-dimensional matrix `OSpMat`.
-/

namespace InfoGeometry.SuperGrassmannian.QuantizedSuperGrassmannianSeamBridge

open Matrix Complex
open InfoGeometry.Clifford.WeylMoyalSuperGrassmannian
open InfoGeometry.Canonical.MoyalQuantumTorus
open InfoGeometry.SuperGrassmannian.OrthosymplecticSupermatrixBerezinian
open InfoGeometry.Physics.HfbOrthogonalGrassmannian

/-! ## Layer 1: Classical Limit, First-Order Symplectic Correspondence & `OSp` Symplectic Alignment -/

section Layer1WeylMoyal

/-- Canonical lift of a linear 4D phase-space observable into `AffineObservable R`. -/
def linearAffineObservable {R : Type*} [Zero R] (u : PhaseSpace4 R) : AffineObservable R :=
  (0, u)

/-- **Layer 1 Classical Limit & First-Order Correspondence**:
At `ℏ = 0` the parameter-scaled pairing `starCommutator` vanishes identically, while for any
`ℏ : R` and affine observables `F, G`, `starCommutator ℏ F.2 G.2` equals the evaluation of
`ℏ • affinePoissonBracket F G` at every phase-space point `x`. -/
theorem weylMoyal_classical_limit_and_first_order {R : Type*} [Ring R]
    (ℏ : R) (u v : PhaseSpace4 R) (F G : AffineObservable R) (x : PhaseSpace4 R) :
    starCommutator 0 u v = 0 ∧
      starCommutator ℏ F.2 G.2 = ℏ * (affinePoissonBracket F G).1 ∧
      affineEval (ℏ • affinePoissonBracket F G) x = starCommutator ℏ F.2 G.2 := by
  refine ⟨star_commutator_classical_limit u v, rfl, ?_⟩
  simp only [affineEval, affinePoissonBracket, Prod.smul_fst, Prod.smul_snd, smul_zero,
    smul_eq_mul, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
  rfl

/-- **Layer 1 Darboux CCR vs. Affine Poisson Correspondence**:
Matches `[q₁, p₁]_⋆ = ℏ` and `[p₁, q₁]_⋆ = -ℏ` against the central unit
`affinePoissonBracket (0, q₁) (0, p₁) = (1, 0)`. -/
theorem weylMoyal_darboux_correspondence {R : Type*} [Ring R] (ℏ : R) :
    starCommutator ℏ (q1 : PhaseSpace4 R) p1 = ℏ ∧
      starCommutator ℏ (p1 : PhaseSpace4 R) q1 = -ℏ ∧
      affinePoissonBracket (linearAffineObservable (q1 : PhaseSpace4 R))
        (linearAffineObservable p1) = (1, 0) :=
  ⟨ccr_q1_p1 ℏ, ccr_p1_q1 ℏ, affinePoissonBracket_q1_p1⟩

/-- Equivalence between the 2-block bosonic index `Fin 2 ⊕ Fin 2` of `OSpMat n 2` and `Fin 4`
of `PhaseSpace4`. -/
def fin2SumFin2EquivFin4 : Fin 2 ⊕ Fin 2 ≃ Fin 4 :=
  finSumFinEquiv

/-- **Cross-Layer Symplectic Form Alignment**:
The `4 × 4` canonical symplectic matrix `symplecticMatrix R` from `WeylMoyalSuperGrassmannian`
agrees entrywise under `fin2SumFin2EquivFin4` with the `b = 2` bosonic orthosymplectic form
`ospSympForm 2 R` from `OrthosymplecticSupermatrixBerezinian`. -/
theorem symplecticMatrix_reindex_eq_ospSympForm2 (R : Type*) [Ring R] :
    Matrix.reindex fin2SumFin2EquivFin4.symm fin2SumFin2EquivFin4.symm (symplecticMatrix R) =
      ospSympForm 2 R := by
  have hL0 : fin2SumFin2EquivFin4 (Sum.inl 0) = 0 := rfl
  have hL1 : fin2SumFin2EquivFin4 (Sum.inl 1) = 1 := rfl
  have hR0 : fin2SumFin2EquivFin4 (Sum.inr 0) = 2 := rfl
  have hR1 : fin2SumFin2EquivFin4 (Sum.inr 1) = 3 := rfl
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.reindex_apply, hL0, hL1, hR0, hR1, symplecticMatrix, ospSympForm]

/-- The 4D symplectic form `symplecticForm u v` equals the bilinear pairing induced by
`ospSympForm 2 R` on `Fin 2 ⊕ Fin 2`. -/
theorem symplecticForm_eq_ospSympForm2_pairing {R : Type*} [Ring R] (u v : PhaseSpace4 R) :
    symplecticForm u v =
      ∑ i : Fin 2 ⊕ Fin 2, ∑ j : Fin 2 ⊕ Fin 2,
        u (fin2SumFin2EquivFin4 i) * ospSympForm 2 R i j * v (fin2SumFin2EquivFin4 j) := by
  have hL0 : fin2SumFin2EquivFin4 (Sum.inl 0) = 0 := rfl
  have hL1 : fin2SumFin2EquivFin4 (Sum.inl 1) = 1 := rfl
  have hR0 : fin2SumFin2EquivFin4 (Sum.inr 0) = 2 := rfl
  have hR1 : fin2SumFin2EquivFin4 (Sum.inr 1) = 3 := rfl
  simp only [Fintype.sum_sum_type, Fin.sum_univ_two, Fin.isValue, hL0, hL1, hR0, hR1,
    ospSympForm, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
    Matrix.one_apply, Matrix.neg_apply, zero_ne_one, one_ne_zero, ↓reduceIte,
    mul_zero, zero_mul, add_zero, zero_add, mul_one, mul_neg, neg_zero]
  unfold symplecticForm
  noncomm_ring

end Layer1WeylMoyal

/-! ## Layer 2: `θ = 0` Classical Limit, Moyal Cocycle & Associative Twisted Modes -/

section Layer2QuantumTorus

/-- Moyal 2-cocycle phase factor `exp(i * (θ / 2) * σ(A, B))` on `FourierMode`. -/
noncomputable def moyalCocycle (theta : ℝ) (A B : FourierMode) : ℂ :=
  Complex.exp (Complex.I * ((theta / 2 : ℝ) : ℂ) * ((symplecticExponent A B : ℤ) : ℂ))

/-- Twisted Moyal multiplication on scaled Fourier basis elements `(c, A) ∈ ℂ × FourierMode`:
`(c₁ e_A) ⋆_θ (c₂ e_B) = (c₁ c₂ · moyalCocycle θ A B) e_{A + B}`. -/
noncomputable def twistedModeMul (theta : ℝ) (x y : ℂ × FourierMode) : ℂ × FourierMode :=
  (x.1 * y.1 * moyalCocycle theta x.2 y.2, addMode x.2 y.2)

/-- **Layer 2 `θ = 0` Classical Limit (Quantum Torus Weyl Phase)**:
`quantumTorusPhase 0 = 1`, and at every integer `k : ℤ`, `quantumTorusPhase k = 1`. -/
theorem quantumTorusPhase_classical_limit (k : ℤ) :
    quantumTorusPhase 0 = 1 ∧ quantumTorusPhase (k : ℝ) = 1 := by
  refine ⟨?_, ?_⟩
  · simp [quantumTorusPhase]
  · unfold quantumTorusPhase
    have hexp :
        2 * (Real.pi : ℂ) * Complex.I * ((k : ℝ) : ℂ) =
          (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      push_cast
      ring
    rw [hexp, Complex.exp_int_mul_two_pi_mul_I]

/-- Relation between `moyalCocycle` and `quantumTorusPhase` at rescaled deformation parameter. -/
theorem moyalCocycle_eq_quantumTorusPhase (theta : ℝ) (A B : FourierMode) :
    moyalCocycle (4 * Real.pi * theta) A B =
      quantumTorusPhase (theta * (symplecticExponent A B : ℝ)) := by
  unfold moyalCocycle quantumTorusPhase
  congr 1
  push_cast
  ring

/-- At `θ = 0`, the Moyal cocycle collapses identically to `1`. -/
@[simp] theorem moyalCocycle_zero (A B : FourierMode) :
    moyalCocycle 0 A B = 1 := by
  simp [moyalCocycle]

/-- Skew-symmetry of the symplectic exponent: `σ(B, A) = -σ(A, B)`. -/
theorem symplecticExponent_skew (A B : FourierMode) :
    symplecticExponent B A = -symplecticExponent A B := by
  unfold symplecticExponent
  ring

/-- **Moyal Cocycle Associativity Law**:
Lifts `moyal_phase_cocycle_associative` to the complex phase factor `moyalCocycle`:
`ω_θ(A, B) ω_θ(A + B, C) = ω_θ(B, C) ω_θ(A, B + C)`. -/
theorem moyalCocycle_assoc (theta : ℝ) (A B C : FourierMode) :
    moyalCocycle theta A B * moyalCocycle theta (addMode A B) C =
      moyalCocycle theta B C * moyalCocycle theta A (addMode B C) := by
  unfold moyalCocycle
  rw [← Complex.exp_add, ← Complex.exp_add]
  have hsyz :
      (symplecticExponent A B : ℂ) + (symplecticExponent (addMode A B) C : ℂ) =
        (symplecticExponent B C : ℂ) + (symplecticExponent A (addMode B C) : ℂ) := by
    exact_mod_cast moyal_phase_cocycle_associative A B C
  have hring :
      Complex.I * ((theta / 2 : ℝ) : ℂ) * (symplecticExponent A B : ℂ) +
        Complex.I * ((theta / 2 : ℝ) : ℂ) * (symplecticExponent (addMode A B) C : ℂ) =
      Complex.I * ((theta / 2 : ℝ) : ℂ) * (symplecticExponent B C : ℂ) +
        Complex.I * ((theta / 2 : ℝ) : ℂ) * (symplecticExponent A (addMode B C) : ℂ) := by
    calc
      Complex.I * ((theta / 2 : ℝ) : ℂ) * (symplecticExponent A B : ℂ) +
          Complex.I * ((theta / 2 : ℝ) : ℂ) * (symplecticExponent (addMode A B) C : ℂ)
          = Complex.I * ((theta / 2 : ℝ) : ℂ) *
              ((symplecticExponent A B : ℂ) + (symplecticExponent (addMode A B) C : ℂ)) := by ring
      _ = Complex.I * ((theta / 2 : ℝ) : ℂ) *
            ((symplecticExponent B C : ℂ) + (symplecticExponent A (addMode B C) : ℂ)) := by
          rw [hsyz]
      _ = Complex.I * ((theta / 2 : ℝ) : ℂ) * (symplecticExponent B C : ℂ) +
            Complex.I * ((theta / 2 : ℝ) : ℂ) * (symplecticExponent A (addMode B C) : ℂ) := by ring
  rw [hring]

/-- **Associativity of Twisted Fourier Mode Multiplication**:
`(x ⋆_θ y) ⋆_θ z = x ⋆_θ (y ⋆_θ z)` for all `x, y, z : ℂ × FourierMode`. -/
theorem twistedModeMul_assoc (theta : ℝ) (x y z : ℂ × FourierMode) :
    twistedModeMul theta (twistedModeMul theta x y) z =
      twistedModeMul theta x (twistedModeMul theta y z) := by
  unfold twistedModeMul
  apply Prod.ext
  · dsimp
    calc
      x.1 * y.1 * moyalCocycle theta x.2 y.2 * z.1 * moyalCocycle theta (addMode x.2 y.2) z.2
          = x.1 * (y.1 * z.1) * (moyalCocycle theta x.2 y.2 * moyalCocycle theta (addMode x.2 y.2) z.2) := by
            ring
      _ = x.1 * (y.1 * z.1) * (moyalCocycle theta y.2 z.2 * moyalCocycle theta x.2 (addMode y.2 z.2)) := by
            rw [moyalCocycle_assoc]
      _ = x.1 * (y.1 * z.1 * moyalCocycle theta y.2 z.2) * moyalCocycle theta x.2 (addMode y.2 z.2) := by
            ring
  · exact addMode_assoc x.2 y.2 z.2

/-- **Classical `θ = 0` Limit of Twisted Mode Multiplication**:
At `θ = 0`, `twistedModeMul 0` reduces to untwisted commutative Fourier convolution. -/
theorem twistedModeMul_theta_zero (x y : ℂ × FourierMode) :
    twistedModeMul 0 x y = (x.1 * y.1, addMode x.2 y.2) := by
  simp [twistedModeMul]

/-- Opposite modes commute under `twistedModeMul θ` and land on the unit mode `⟨0, 0⟩`
with trace `1` and trivial cocycle `1`. -/
theorem twistedModeMul_opposite_trace (theta : ℝ) (A : FourierMode) :
    twistedModeMul theta (1, A) (1, negMode A) = (1, ⟨0, 0⟩) ∧
      twistedModeMul theta (1, negMode A) (1, A) = (1, ⟨0, 0⟩) ∧
      fourierTrace (twistedModeMul theta (1, A) (1, negMode A)).2 = 1 := by
  have h1 : addMode A (negMode A) = ⟨0, 0⟩ := by
    ext <;> simp [addMode, negMode]
  have h2 : addMode (negMode A) A = ⟨0, 0⟩ := by
    ext <;> simp [addMode, negMode]
  have hs1 : moyalCocycle theta A (negMode A) = 1 := by
    simp [moyalCocycle, symplecticExponent_self_neg]
  have hs2 : moyalCocycle theta (negMode A) A = 1 := by
    have hs : symplecticExponent (negMode A) A = 0 := (fourier_trace_cyclicity_opposite A).2.2.2
    simp [moyalCocycle, hs]
  refine ⟨?_, ?_, ?_⟩
  · simp [twistedModeMul, hs1, h1]
  · simp [twistedModeMul, hs2, h2]
  · simp [twistedModeMul, h1, fourierTrace]

/-- Exact trigonometric formula for the Moyal commutator coefficient of two Fourier modes:
`ω_θ(A, B) - ω_θ(B, A) = 2i sin(θ/2 · σ(A, B))`. -/
theorem moyalCocycle_commutator_eq_two_I_sin (theta : ℝ) (A B : FourierMode) :
    moyalCocycle theta A B - moyalCocycle theta B A =
      2 * Complex.I * Complex.sin (((theta / 2 * (symplecticExponent A B : ℝ)) : ℝ) : ℂ) := by
  unfold moyalCocycle
  have hskew : symplecticExponent B A = -symplecticExponent A B := symplecticExponent_skew A B
  rw [hskew]
  have hpos :
      Complex.I * ((theta / 2 : ℝ) : ℂ) * ((symplecticExponent A B : ℤ) : ℂ) =
        (((theta / 2 * (symplecticExponent A B : ℝ)) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  have hneg :
      Complex.I * ((theta / 2 : ℝ) : ℂ) * ((-symplecticExponent A B : ℤ) : ℂ) =
        -((((theta / 2 * (symplecticExponent A B : ℝ)) : ℝ) : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [hpos, hneg, Complex.sin]
  field_simp [Complex.I_ne_zero]
  simp only [Complex.I_sq]
  ring

/-- **First-Order Moyal Commutator Derivative at `θ = 0`**:
Matches the Poisson bracket `(nl - mk) = symplecticExponent A B`:
`d/dθ |_{θ = 0} (ω_θ(A, B) - ω_θ(B, A)) = i · σ(A, B)`. -/
theorem moyalCocycle_commutator_hasDerivAt_zero (A B : FourierMode) :
    HasDerivAt (fun theta : ℝ => moyalCocycle theta A B - moyalCocycle theta B A)
      (Complex.I * (symplecticExponent A B : ℂ)) 0 := by
  have hfun :
      (fun theta : ℝ => moyalCocycle theta A B - moyalCocycle theta B A) =
        fun theta : ℝ =>
          (2 * Complex.I) * ((Real.sin (theta * ((symplecticExponent A B : ℝ) / 2)) : ℝ) : ℂ) := by
    ext theta
    rw [moyalCocycle_commutator_eq_two_I_sin, ← Complex.ofReal_sin]
    have harg : theta / 2 * (symplecticExponent A B : ℝ) =
        theta * ((symplecticExponent A B : ℝ) / 2) := by ring
    rw [harg]
  rw [hfun]
  have hlin :
      HasDerivAt (fun theta : ℝ => theta * ((symplecticExponent A B : ℝ) / 2))
        ((symplecticExponent A B : ℝ) / 2) 0 :=
    ((hasDerivAt_id (0 : ℝ)).mul_const ((symplecticExponent A B : ℝ) / 2)).congr_deriv
      (one_mul _)
  have hsin := hlin.sin.congr_deriv (by rw [zero_mul, Real.cos_zero, one_mul])
  have hscaled := hsin.ofReal_comp.const_mul (2 * Complex.I)
  refine hscaled.congr_deriv ?_
  push_cast
  ring

end Layer2QuantumTorus

/-! ## Layer 3: Classical `OSpMat` Body/Berezinian Reduction & Paired Seam State -/

section Layer3OSpSeam

/-- Paired Option 4B seam state combining:
1. a 4D classical phase-space point `phasePoint : PhaseSpace4 ℝ`,
2. a twisted `𝕋²` Fourier-mode state `torusMode : ℂ × FourierMode` at deformation `theta : ℝ`, and
3. a classical `(2n | 2b)` supermatrix `superMat : OSpMat n b ℝ` with bosonic inverse `Dinv`. -/
structure QuantizedSeamPair (n b : ℕ) where
  theta : ℝ
  phasePoint : PhaseSpace4 ℝ
  torusMode : ℂ × FourierMode
  superMat : OSpMat n b ℝ
  bosonicInv : Matrix (Fin b ⊕ Fin b) (Fin b ⊕ Fin b) ℝ

/-- Construct a classical even block supermatrix `diag(A, D)` out of `embedNambu b A` and a
bosonic block `D`. -/
def embedNambuWithBoson {n b : ℕ} (A : NambuMat n)
    (D : Matrix (Fin b ⊕ Fin b) (Fin b ⊕ Fin b) ℝ) : OSpMat n b ℝ :=
  embedNambu b A + Matrix.fromBlocks 0 0 0 D

/-- Canonical constructive classical witness for `QuantizedSeamPair n b` at `θ = 0`,
with Darboux coordinate `q₁`, fundamental torus mode `(1, ⟨1, 0⟩)`, and identity `OSpMat`
body block `I_{2n|2b}`. -/
def canonicalClassicalSeamPair (n b : ℕ) : QuantizedSeamPair n b where
  theta := 0
  phasePoint := q1
  torusMode := (1, ⟨1, 0⟩)
  superMat := embedNambuWithBoson (1 : NambuMat n) (1 : Matrix (Fin b ⊕ Fin b) (Fin b ⊕ Fin b) ℝ)
  bosonicInv := 1

instance (n b : ℕ) : Inhabited (QuantizedSeamPair n b) :=
  ⟨canonicalClassicalSeamPair n b⟩

theorem embedNambuWithBoson_eq_fromBlocks {n b : ℕ} (A : NambuMat n)
    (D : Matrix (Fin b ⊕ Fin b) (Fin b ⊕ Fin b) ℝ) :
    embedNambuWithBoson A D = Matrix.fromBlocks A 0 0 D := by
  unfold embedNambuWithBoson embedNambu
  rw [Matrix.fromBlocks_add, add_zero, zero_add, zero_add, zero_add]

theorem embedNambuWithBoson_isEven {n b : ℕ} (A : NambuMat n)
    (D : Matrix (Fin b ⊕ Fin b) (Fin b ⊕ Fin b) ℝ) :
    IsEvenSuperMat (embedNambuWithBoson A D) := by
  rw [embedNambuWithBoson_eq_fromBlocks]
  exact ⟨toBlocks_fromBlocks₁₂ _ _ _ _, toBlocks_fromBlocks₂₁ _ _ _ _⟩

/-- **Layer 3 `OSpMat` Body/Berezinian Reduction**:
For `M = embedNambuWithBoson A D`, `M` is even, `bodyPart M = M`, `oddPart M = 0`,
`supertrace M = A.trace - D.trace`, `berezinianRatio M Dinv = A.det / D.det`, and
`det (bodyPart M) = A.det * D.det`. -/
theorem ospMat_embedNambu_berezinian_reduction {n b : ℕ} (A : NambuMat n)
    (D Dinv : Matrix (Fin b ⊕ Fin b) (Fin b ⊕ Fin b) ℝ) :
    IsEvenSuperMat (embedNambuWithBoson A D) ∧
      bodyPart (embedNambuWithBoson A D) = embedNambuWithBoson A D ∧
      oddPart (embedNambuWithBoson A D) = 0 ∧
      supertrace (embedNambuWithBoson A D) = A.trace - D.trace ∧
      berezinianRatio (embedNambuWithBoson A D) Dinv = A.det / D.det ∧
      (bodyPart (embedNambuWithBoson A D)).det = A.det * D.det := by
  have hev := embedNambuWithBoson_isEven A D
  have hblocks := embedNambuWithBoson_eq_fromBlocks A D
  refine ⟨hev, ?_, ?_, ?_, ?_, ?_⟩
  · unfold bodyPart
    rw [hblocks, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₂₂]
  · unfold oddPart
    rw [hblocks, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁, Matrix.fromBlocks_zero]
  · unfold supertrace
    rw [hblocks, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₂₂]
  · rw [berezinianRatio_body_eq hev Dinv, hblocks, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₂₂]
  · rw [det_bodyPart, hblocks, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₂₂]

/-- **Paired Seam Composition Law (Option 4B)**:
Composes two paired seam states `s₁, s₂` sharing deformation `θ` and whose `OSpMat` sectors are
even body supermatrices:
- the `𝕋²` quantum-torus sector multiplies associatively via `twistedModeMul θ`,
- the classical `OSpMat` sector multiplies as an even supermatrix with multiplicative
  `berezinianRatio` and vanishing commutator `supertrace`. -/
theorem paired_seam_composition_law {n b : ℕ} (s₁ s₂ : QuantizedSeamPair n b)
    (hθ : s₁.theta = s₂.theta)
    (hM₁ : IsEvenSuperMat s₁.superMat) (hM₂ : IsEvenSuperMat s₂.superMat)
    (Dinv₁₂ : Matrix (Fin b ⊕ Fin b) (Fin b ⊕ Fin b) ℝ) :
    IsEvenSuperMat (s₁.superMat * s₂.superMat) ∧
      berezinianRatio (s₁.superMat * s₂.superMat) Dinv₁₂ =
        berezinianRatio s₁.superMat s₁.bosonicInv *
          berezinianRatio s₂.superMat s₂.bosonicInv ∧
      supertrace (superBracket false false s₁.superMat s₂.superMat) = 0 ∧
      (∀ z : ℂ × FourierMode,
        twistedModeMul s₁.theta (twistedModeMul s₁.theta s₁.torusMode s₂.torusMode) z =
          twistedModeMul s₂.theta s₁.torusMode (twistedModeMul s₂.theta s₂.torusMode z)) := by
  have h12 : s₁.superMat * s₂.superMat =
      Matrix.fromBlocks (s₁.superMat.toBlocks₁₁ * s₂.superMat.toBlocks₁₁) 0 0
        (s₁.superMat.toBlocks₂₂ * s₂.superMat.toBlocks₂₂) := by
    conv_lhs =>
      rw [← Matrix.fromBlocks_toBlocks s₁.superMat, ← Matrix.fromBlocks_toBlocks s₂.superMat]
    rw [hM₁.1, hM₁.2, hM₂.1, hM₂.2, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  have hev12 : IsEvenSuperMat (s₁.superMat * s₂.superMat) := by
    rw [h12]
    exact ⟨toBlocks_fromBlocks₁₂ _ _ _ _, toBlocks_fromBlocks₂₁ _ _ _ _⟩
  refine ⟨hev12, ?_, ?_, ?_⟩
  · exact berezinianRatio_body_mul hM₁ hM₂ s₁.bosonicInv s₂.bosonicInv Dinv₁₂
  · exact supertrace_superBracket_zero (p := false) (q := false) hM₁ hM₂
  · intro z
    rw [← hθ]
    exact twistedModeMul_assoc s₁.theta s₁.torusMode s₂.torusMode z

/-- **Joint Three-Layer Classical Reduction (`ℏ = 0, θ = 0`, Even Body `OSpMat`)**:
Simultaneously reduces all three layers to their commutative/classical limits. -/
theorem three_layer_classical_seam_reduction {n b : ℕ} (s : QuantizedSeamPair n b)
    (hθ : s.theta = 0) (hM : IsEvenSuperMat s.superMat)
    (v : PhaseSpace4 ℝ) (y : ℂ × FourierMode) :
    starCommutator 0 s.phasePoint v = 0 ∧
      quantumTorusPhase s.theta = 1 ∧
      twistedModeMul s.theta s.torusMode y =
        (s.torusMode.1 * y.1, addMode s.torusMode.2 y.2) ∧
      berezinianRatio s.superMat s.bosonicInv =
        s.superMat.toBlocks₁₁.det / s.superMat.toBlocks₂₂.det ∧
      bodyPart s.superMat = s.superMat := by
  refine ⟨star_commutator_classical_limit s.phasePoint v, ?_, ?_, ?_, ?_⟩
  · rw [hθ]
    exact (quantumTorusPhase_classical_limit 0).1
  · rw [hθ]
    exact twistedModeMul_theta_zero s.torusMode y
  · exact berezinianRatio_body_eq hM s.bosonicInv
  · unfold bodyPart
    conv_rhs => rw [← Matrix.fromBlocks_toBlocks s.superMat]
    rw [hM.1, hM.2]

/-- Verification of the canonical classical seam witness `canonicalClassicalSeamPair n b`. -/
theorem canonicalClassicalSeamPair_properties (n b : ℕ) :
    IsEvenSuperMat (canonicalClassicalSeamPair n b).superMat ∧
      berezinianRatio (canonicalClassicalSeamPair n b).superMat
        (canonicalClassicalSeamPair n b).bosonicInv = 1 ∧
      supertrace (canonicalClassicalSeamPair n b).superMat =
        2 * (n : ℝ) - 2 * (b : ℝ) ∧
      quantumTorusPhase (canonicalClassicalSeamPair n b).theta = 1 := by
  have hred := ospMat_embedNambu_berezinian_reduction (1 : NambuMat n)
    (1 : Matrix (Fin b ⊕ Fin b) (Fin b ⊕ Fin b) ℝ) 1
  refine ⟨hred.1, ?_, ?_, (quantumTorusPhase_classical_limit 0).1⟩
  · dsimp [canonicalClassicalSeamPair]
    rw [hred.2.2.2.2.1, Matrix.det_one, Matrix.det_one, div_one]
  · dsimp [canonicalClassicalSeamPair]
    rw [hred.2.2.2.1, Matrix.trace_one, Matrix.trace_one, Fintype.card_sum,
      Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    push_cast
    ring

end Layer3OSpSeam

/-! ## Layer 4: Finite-Matrix CCR No-Go / Trace Obstruction Theorem -/

section FiniteMatrixCCRObstruction

/-- **General Finite-Matrix CCR Trace Obstruction (Characteristic 0 Fields)**:
For any `d : ℕ` with `0 < d`, any field `K` of characteristic `0`, any nonzero scalar `c : K`,
and any finite `d × d` matrices `A, B : Matrix (Fin d) (Fin d) K`:
1. `(A * B - B * A).trace = 0`,
2. `(c • (1 : Matrix (Fin d) (Fin d) K)).trace = c * (d : K) ≠ 0`,
3. consequently `A * B - B * A ≠ c • (1 : Matrix (Fin d) (Fin d) K)`. -/
theorem finite_matrix_ccr_obstruction {K : Type*} [Field K] [CharZero K]
    {d : ℕ} (hd : 0 < d) {c : K} (hc : c ≠ 0) (A B : Matrix (Fin d) (Fin d) K) :
    (A * B - B * A).trace = 0 ∧
      (c • (1 : Matrix (Fin d) (Fin d) K)).trace = c * (d : K) ∧
      c * (d : K) ≠ 0 ∧
      A * B - B * A ≠ c • (1 : Matrix (Fin d) (Fin d) K) := by
  have htr_comm : (A * B - B * A).trace = 0 := by
    rw [Matrix.trace_sub, Matrix.trace_mul_comm A B, sub_self]
  have htr_one : (c • (1 : Matrix (Fin d) (Fin d) K)).trace = c * (d : K) := by
    rw [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
  have hd_ne : (d : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hd)
  have hcd_ne : c * (d : K) ≠ 0 := mul_ne_zero hc hd_ne
  refine ⟨htr_comm, htr_one, hcd_ne, ?_⟩
  intro heq
  have htr := congrArg Matrix.trace heq
  rw [htr_comm, htr_one] at htr
  exact hcd_ne htr.symm

/-- **Real Finite-Matrix CCR No-Go Theorem (`A * B - B * A ≠ 1`)**:
Specialized to `K = ℝ` and `c = 1`, with explicit trace witness `0 ≠ (d : ℝ)`. -/
theorem finite_matrix_ccr_trace_obstruction_real {d : ℕ} (hd : 0 < d)
    (A B : Matrix (Fin d) (Fin d) ℝ) :
    (A * B - B * A).trace = 0 ∧
      (1 : Matrix (Fin d) (Fin d) ℝ).trace = (d : ℝ) ∧
      (A * B - B * A).trace ≠ (1 : Matrix (Fin d) (Fin d) ℝ).trace ∧
      A * B - B * A ≠ (1 : Matrix (Fin d) (Fin d) ℝ) := by
  have h := finite_matrix_ccr_obstruction (K := ℝ) hd (one_ne_zero : (1 : ℝ) ≠ 0) A B
  rw [one_smul, one_mul] at h
  refine ⟨h.1, h.2.1, ?_, h.2.2.2⟩
  rw [h.1, h.2.1]
  exact h.2.2.1.symm

/-- **Complex Finite-Matrix CCR No-Go Theorem (`A * B - B * A ≠ c • 1`)**:
Covers `c = Complex.I * ℏ` and `c = 1` on finite-dimensional complex matrices. -/
theorem finite_matrix_ccr_trace_obstruction_complex {d : ℕ} (hd : 0 < d)
    {c : ℂ} (hc : c ≠ 0) (A B : Matrix (Fin d) (Fin d) ℂ) :
    (A * B - B * A).trace = 0 ∧
      (c • (1 : Matrix (Fin d) (Fin d) ℂ)).trace = c * (d : ℂ) ∧
      A * B - B * A ≠ c • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  have h := finite_matrix_ccr_obstruction (K := ℂ) hd hc A B
  exact ⟨h.1, h.2.1, h.2.2.2⟩

/-- **Orthosymplectic Supermatrix `OSpMat` CCR No-Go Theorem**:
For any `n, b : ℕ` with `0 < n + b` and any nonzero `ℏ : ℝ`:
1. No pair `A, B : OSpMat n b ℝ` can satisfy `[A, B] = ℏ • 1`, because ordinary matrix trace
   vanishes on `[A, B]` while `(ℏ • 1).trace = ℏ * (2 * n + 2 * b : ℝ) ≠ 0`.
2. Moreover, whenever `n ≠ b` (e.g. `OSp(120|24)`), no odd pair `X, Y : OSpMat n b ℝ` can
   satisfy the odd superbracket CCR `{X, Y} = ℏ • 1`, because `supertrace {X, Y} = 0` while
   `supertrace (ℏ • 1) = ℏ * ((2 * n : ℝ) - (2 * b : ℝ)) ≠ 0`.

This formally proves why canonical Moyal/CCR quantization cannot be faithfully represented
inside finite-dimensional `OSpMat n b ℝ` without infinite-dimensional Fock/Toeplitz or formal
`ℂ[[ℏ]]` series extension. -/
theorem ospMat_ccr_trace_obstruction {n b : ℕ} (hnb : 0 < n + b) {ℏ : ℝ} (hℏ : ℏ ≠ 0)
    (A B : OSpMat n b ℝ) :
    (A * B - B * A).trace = 0 ∧
      (ℏ • (1 : OSpMat n b ℝ)).trace = ℏ * (2 * (n : ℝ) + 2 * (b : ℝ)) ∧
      A * B - B * A ≠ ℏ • (1 : OSpMat n b ℝ) := by
  have htr_comm : (A * B - B * A).trace = 0 := by
    rw [Matrix.trace_sub, Matrix.trace_mul_comm A B, sub_self]
  have htr_one : (ℏ • (1 : OSpMat n b ℝ)).trace = ℏ * (2 * (n : ℝ) + 2 * (b : ℝ)) := by
    rw [Matrix.trace_smul, Matrix.trace_one, smul_eq_mul]
    simp only [Fintype.card_sum, Fintype.card_fin]
    push_cast
    ring
  have hdim_pos : (0 : ℝ) < 2 * (n : ℝ) + 2 * (b : ℝ) := by
    have hcast : (0 : ℝ) < ((n + b : ℕ) : ℝ) := Nat.cast_pos.mpr hnb
    push_cast at hcast
    linarith
  have hne : ℏ * (2 * (n : ℝ) + 2 * (b : ℝ)) ≠ 0 :=
    mul_ne_zero hℏ (ne_of_gt hdim_pos)
  refine ⟨htr_comm, htr_one, ?_⟩
  intro heq
  have htr := congrArg Matrix.trace heq
  rw [htr_comm, htr_one] at htr
  exact hne htr.symm

/-- Supertrace obstruction for odd-odd anticommutators in `OSpMat n b ℝ` when `n ≠ b`. -/
theorem ospMat_odd_anticomm_supertrace_obstruction {n b : ℕ} (hnb : n ≠ b)
    {ℏ : ℝ} (hℏ : ℏ ≠ 0) {X Y : OSpMat n b ℝ}
    (hX : IsOddSuperMat X) (hY : IsOddSuperMat Y) :
    supertrace (superBracket true true X Y) = 0 ∧
      supertrace (ℏ • (1 : OSpMat n b ℝ)) = ℏ * (2 * (n : ℝ) - 2 * (b : ℝ)) ∧
      superBracket true true X Y ≠ ℏ • (1 : OSpMat n b ℝ) := by
  have hstr_anti : supertrace (superBracket true true X Y) = 0 :=
    supertrace_superBracket_zero (p := true) (q := true) hX hY
  have hstr_one : supertrace (ℏ • (1 : OSpMat n b ℝ)) = ℏ * (2 * (n : ℝ) - 2 * (b : ℝ)) := by
    rw [supertrace_smul]
    unfold supertrace
    rw [show (1 : OSpMat n b ℝ) = Matrix.fromBlocks 1 0 0 1 from Matrix.fromBlocks_one.symm,
      toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₂₂, Matrix.trace_one, Matrix.trace_one,
      Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    push_cast
    ring
  have hdiff_ne : 2 * (n : ℝ) - 2 * (b : ℝ) ≠ 0 := by
    intro hzero
    have hnat : (n : ℝ) = (b : ℝ) := by linarith
    exact hnb (Nat.cast_injective hnat)
  have hne : ℏ * (2 * (n : ℝ) - 2 * (b : ℝ)) ≠ 0 := mul_ne_zero hℏ hdiff_ne
  refine ⟨hstr_anti, hstr_one, ?_⟩
  intro heq
  have hstr := congrArg supertrace heq
  rw [hstr_anti, hstr_one] at hstr
  exact hne hstr.symm

end FiniteMatrixCCRObstruction

/-! ## Master Option 4B Seam Closure Synthesis -/

/-- **Master Seam Closure Theorem (Option 4B)**:
Packages all four layers of the quantized super-Grassmannian seam:
1. Layer 1 (`WeylMoyalSuperGrassmannian`): `ℏ = 0` classical limit, first-order Poisson
   correspondence, and exact `symplecticMatrix` ↔ `ospSympForm 2` alignment;
2. Layer 2 (`MoyalQuantumTorus`): `θ = 0` classical limit (`quantumTorusPhase 0 = 1`),
   cocycle associativity, and associative twisted Fourier mode multiplication;
3. Layer 3 (`OrthosymplecticSupermatrixBerezinian`): `embedNambuWithBoson` even body/Berezinian
   reduction;
4. Layer 4 (No-Go): finite-matrix CCR trace obstruction on `Matrix (Fin d) (Fin d) ℝ` and
   `OSpMat n b ℝ`. -/
theorem quantized_super_grassmannian_seam_closure {n b d : ℕ}
    (hd : 0 < d) (hnb : 0 < n + b) {ℏ : ℝ} (hℏ : ℏ ≠ 0)
    (u v : PhaseSpace4 ℝ) (F G : AffineObservable ℝ)
    (theta : ℝ) (x y z : ℂ × FourierMode)
    (A : NambuMat n) (D Dinv : Matrix (Fin b ⊕ Fin b) (Fin b ⊕ Fin b) ℝ)
    (M₁ M₂ : Matrix (Fin d) (Fin d) ℝ) (X₁ X₂ : OSpMat n b ℝ) :
    (starCommutator 0 u v = 0 ∧
      starCommutator ℏ F.2 G.2 = ℏ * (affinePoissonBracket F G).1 ∧
      Matrix.reindex fin2SumFin2EquivFin4.symm fin2SumFin2EquivFin4.symm (symplecticMatrix ℝ) =
        ospSympForm 2 ℝ) ∧
    (quantumTorusPhase 0 = 1 ∧
      twistedModeMul theta (twistedModeMul theta x y) z =
        twistedModeMul theta x (twistedModeMul theta y z) ∧
      twistedModeMul 0 x y = (x.1 * y.1, addMode x.2 y.2)) ∧
    (IsEvenSuperMat (embedNambuWithBoson A D) ∧
      berezinianRatio (embedNambuWithBoson A D) Dinv = A.det / D.det ∧
      supertrace (embedNambuWithBoson A D) = A.trace - D.trace) ∧
    (M₁ * M₂ - M₂ * M₁ ≠ (1 : Matrix (Fin d) (Fin d) ℝ) ∧
      X₁ * X₂ - X₂ * X₁ ≠ ℏ • (1 : OSpMat n b ℝ)) := by
  have h1 := weylMoyal_classical_limit_and_first_order ℏ u v F G u
  have h2 := ospMat_embedNambu_berezinian_reduction A D Dinv
  have h3 := finite_matrix_ccr_trace_obstruction_real hd M₁ M₂
  have h4 := ospMat_ccr_trace_obstruction hnb hℏ X₁ X₂
  exact ⟨⟨h1.1, h1.2.1, symplecticMatrix_reindex_eq_ospSympForm2 ℝ⟩,
    ⟨(quantumTorusPhase_classical_limit 0).1, twistedModeMul_assoc theta x y z,
      twistedModeMul_theta_zero x y⟩,
    ⟨h2.1, h2.2.2.2.2.1, h2.2.2.2.1⟩,
    ⟨h3.2.2.2, h4.2.2⟩⟩

end InfoGeometry.SuperGrassmannian.QuantizedSuperGrassmannianSeamBridge
