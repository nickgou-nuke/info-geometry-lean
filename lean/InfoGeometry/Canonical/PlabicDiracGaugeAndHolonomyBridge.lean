/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.FinitePlabicKasteleyn
import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Hermitian

/-!
# Kasteleyn–Dirac Vertex-Gauge Block Covariance & Periodic `U(1)` Lattice Holonomies

This owner separates two mathematically distinct gauge structures cleanly:

1. **`KasteleynDiracGaugeCovariance`** (`FinitePlabicGraph`):
   Lifts `FinitePlabicKasteleyn.vertexGaugeSign` into the bipartite block-diagonal
   involution `vertexGaugeBlock G gB gW = diag(gB) ⊕ diag(gW)` on `Black ⊕ White`,
   proving:
   * `vertexGaugeBlock` is unitary/self-adjoint and commutes with `kreinSignature`.
   * Exact block conjugation `edgeSumDirac (S.vertexGauge ...) = U * edgeSumDirac S * U`
     and squared-Dirac covariance `(D')^2 = U D^2 U`.
   * Sufficient even-incidence cycle criterion `vertexGaugeFactor_prod_eq_one_of_even_counts`
     discharging `hbalanced` whenever every vertex appears an even number of times
     as an endpoint along a face edge list.
2. **`PeriodicU1Holonomy`** (strictly separate from Kasteleyn `ℤ/2` signs):
   Defines `U(1)` Peierls-phase hopping operators on periodic 1D rings (`Fin L`) and
   2D tori (`Fin Lx × Fin Ly`), proving Hermiticity, diagonal `U(1)` gauge covariance
   `H' = G H Gᴴ`, and gauge invariance of closed 1D ring holonomies, 2D plaquette
   fluxes, and non-contractible `x`/`y`-cycle Wilson loops.
-/

noncomputable section

namespace InfoGeometry.Canonical.PlabicDiracGaugeAndHolonomyBridge

open Matrix
open scoped BigOperators
open InfoGeometry.Canonical.FinitePlabicKasteleyn
open InfoGeometry.Canonical.PlabicDiracKrein

section KasteleynDiracGaugeCovariance

/-- Bipartite block-diagonal gauge matrix `diag(gB) ⊕ diag(gW)` acting on `G.Black ⊕ G.White`. -/
def vertexGaugeBlock (G : FinitePlabicGraph) {R : Type*} [CommRing R]
    (gB : G.Black → ℤ) (gW : G.White → ℤ) :
    Matrix (G.Black ⊕ G.White) (G.Black ⊕ G.White) R :=
  Matrix.fromBlocks
    (Matrix.diagonal (fun b => (gB b : R))) 0
    0 (Matrix.diagonal (fun w => (gW w : R)))

theorem vertexGaugeBlock_sq_one (G : FinitePlabicGraph) {R : Type*} [CommRing R]
    (gB : G.Black → ℤ) (gW : G.White → ℤ)
    (hgB : ∀ b, gB b * gB b = 1) (hgW : ∀ w, gW w * gW w = 1) :
    vertexGaugeBlock (R := R) G gB gW * vertexGaugeBlock (R := R) G gB gW = 1 := by
  ext (i | i) (j | j)
  · simp only [vertexGaugeBlock, Matrix.fromBlocks_multiply, Matrix.mul_zero, add_zero,
      Matrix.fromBlocks_apply₁₁, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply,
      Matrix.one_apply, Sum.inl.injEq]
    split_ifs with h
    · subst h; rw [← Int.cast_mul, hgB, Int.cast_one]
    · rfl
  · simp [vertexGaugeBlock]
  · simp [vertexGaugeBlock]
  · simp only [vertexGaugeBlock, Matrix.fromBlocks_multiply, Matrix.zero_mul, zero_add,
      Matrix.fromBlocks_apply₂₂, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply,
      Matrix.one_apply, Sum.inr.injEq]
    split_ifs with h
    · subst h; rw [← Int.cast_mul, hgW, Int.cast_one]
    · rfl

theorem vertexGaugeBlock_conjTranspose (G : FinitePlabicGraph) {R : Type*} [CommRing R]
    [StarRing R] (gB : G.Black → ℤ) (gW : G.White → ℤ) :
    (vertexGaugeBlock (R := R) G gB gW).conjTranspose =
      vertexGaugeBlock (R := R) G gB gW := by
  unfold vertexGaugeBlock
  rw [Matrix.fromBlocks_conjTranspose]
  have hB : (Matrix.diagonal (fun b : G.Black => (gB b : R))).conjTranspose =
      Matrix.diagonal (fun b : G.Black => (gB b : R)) := by
    rw [Matrix.diagonal_conjTranspose]
    congr 1
    funext b
    simp
  have hW : (Matrix.diagonal (fun w : G.White => (gW w : R))).conjTranspose =
      Matrix.diagonal (fun w : G.White => (gW w : R)) := by
    rw [Matrix.diagonal_conjTranspose]
    congr 1
    funext w
    simp
  rw [hB, hW]
  simp

theorem vertexGaugeBlock_comm_kreinSignature (G : FinitePlabicGraph) {R : Type*} [CommRing R]
    [StarRing R] (gB : G.Black → ℤ) (gW : G.White → ℤ) :
    vertexGaugeBlock (R := R) G gB gW * kreinSignature =
      kreinSignature * vertexGaugeBlock (R := R) G gB gW := by
  ext (i | i) (j | j) <;>
    simp [vertexGaugeBlock, kreinSignature, Matrix.one_apply]
  · split_ifs with h <;> simp [h]
  · split_ifs with h <;> simp [h]

/-- **Block-Matrix Vertex-Gauge Covariance (`edgeSumDirac_vertexGauge`)**:
    Transforming a `KasteleynSigning` by a balanced vertex gauge conjugates the
    bipartite `edgeSumDirac` operator by `vertexGaugeBlock G gB gW`. -/
theorem edgeSumDirac_vertexGauge (G : FinitePlabicGraph) {R : Type*} [CommRing R]
    [StarRing R] (S : KasteleynSigning G) (gB : G.Black → ℤ) (gW : G.White → ℤ)
    (hgB : ∀ b, gB b * gB b = 1) (hgW : ∀ w, gW w * gW w = 1)
    (hbalanced : ∀ f,
      ((G.faceBoundary f).map (vertexGaugeFactor G gB gW)).prod = 1)
    (weight : G.Edge → R) :
    edgeSumDirac (S.vertexGauge G gB gW hgB hgW hbalanced) weight =
      vertexGaugeBlock (R := R) G gB gW *
        edgeSumDirac S weight *
          vertexGaugeBlock (R := R) G gB gW := by
  have hK := edgeSumMatrix_vertexGauge_eq_diagonal S gB gW hgB hgW hbalanced weight
  have hKc : (edgeSumMatrix (S.vertexGauge G gB gW hgB hgW hbalanced) weight).conjTranspose =
      Matrix.diagonal (fun b : G.Black => (gB b : R)) *
        (edgeSumMatrix S weight).conjTranspose *
          Matrix.diagonal (fun w : G.White => (gW w : R)) := by
    rw [hK]
    simp only [Matrix.conjTranspose_mul, Matrix.diagonal_conjTranspose]
    have hgBc : star (fun b : G.Black => (gB b : R)) = (fun b : G.Black => (gB b : R)) := by
      funext b; exact star_intCast _
    have hgWc : star (fun w : G.White => (gW w : R)) = (fun w : G.White => (gW w : R)) := by
      funext w; exact star_intCast _
    rw [hgBc, hgWc, Matrix.mul_assoc]
  unfold edgeSumDirac diracDHK vertexGaugeBlock
  rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  rw [← hKc, ← hK]

/-- **Squared Dirac Vertex-Gauge Covariance (`edgeSumDirac_sq_vertexGauge`)**:
    Under a balanced vertex sign change, `D' * D' = U * (D * D) * U`. -/
theorem edgeSumDirac_sq_vertexGauge (G : FinitePlabicGraph) {R : Type*} [CommRing R]
    [StarRing R] (S : KasteleynSigning G) (gB : G.Black → ℤ) (gW : G.White → ℤ)
    (hgB : ∀ b, gB b * gB b = 1) (hgW : ∀ w, gW w * gW w = 1)
    (hbalanced : ∀ f,
      ((G.faceBoundary f).map (vertexGaugeFactor G gB gW)).prod = 1)
    (weight : G.Edge → R) :
    let S' := S.vertexGauge G gB gW hgB hgW hbalanced
    let U : Matrix (G.Black ⊕ G.White) (G.Black ⊕ G.White) R := vertexGaugeBlock G gB gW
    edgeSumDirac S' weight * edgeSumDirac S' weight =
      U * (edgeSumDirac S weight * edgeSumDirac S weight) * U := by
  intro S' U
  rw [edgeSumDirac_vertexGauge G S gB gW hgB hgW hbalanced weight]
  have hU : U * U = 1 := vertexGaugeBlock_sq_one G gB gW hgB hgW
  calc
    (U * edgeSumDirac S weight * U) * (U * edgeSumDirac S weight * U) =
        U * edgeSumDirac S weight * (U * U) * edgeSumDirac S weight * U := by
          simp only [Matrix.mul_assoc]
    _ = U * (edgeSumDirac S weight * edgeSumDirac S weight) * U := by
          rw [hU, Matrix.mul_one]
          simp only [Matrix.mul_assoc]

private lemma list_map_prod_eq_finset_pow {V : Type*} [Fintype V] [DecidableEq V]
    (g : V → ℤ) (xs : List V) :
    (xs.map g).prod = ∏ v : V, g v ^ xs.count v := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.prod_cons, ih, List.count_cons, beq_iff_eq]
    have hsplit : ∀ v : V,
        g v ^ (as.count v + if a = v then 1 else 0) =
          g v ^ as.count v * (if v = a then g a else 1) := by
      intro v
      by_cases hva : v = a
      · subst hva; simp [pow_succ]
      · have hav : a ≠ v := fun h => hva h.symm
        simp [hva, hav]
    simp_rw [hsplit]
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq']
    simp [Finset.mem_univ, mul_comm]

private lemma list_prod_pow_eq_one_of_even_count {V : Type*} [Fintype V] [DecidableEq V]
    (g : V → ℤ) (hg : ∀ v, g v * g v = 1) (xs : List V)
    (heven : ∀ v : V, Even (xs.count v)) :
    (xs.map g).prod = 1 := by
  rw [list_map_prod_eq_finset_pow]
  apply Finset.prod_eq_one
  intro v _
  rcases heven v with ⟨k, hk⟩
  rw [hk, ← two_mul, pow_mul, sq, hg, one_pow]

private lemma list_prod_vertexGaugeFactor_split (G : FinitePlabicGraph)
    (gB : G.Black → ℤ) (gW : G.White → ℤ) (l : List G.Edge) :
    (l.map (vertexGaugeFactor G gB gW)).prod =
      ((l.map G.blackEndpoint).map gB).prod * ((l.map G.whiteEndpoint).map gW).prod := by
  induction l with
  | nil => simp
  | cons e es ih =>
    simp only [List.map_cons, List.prod_cons]
    rw [ih]
    dsimp [vertexGaugeFactor]
    ring

/-- **Even-Incidence Cycle Balance (`vertexGaugeFactor_prod_eq_one_of_even_counts`)**:
    Whenever every black and white vertex appears an even number of times as an
    endpoint along a face edge list `l`, the product of vertex-gauge factors around
    `l` equals `1` (automatically discharging `hbalanced`). -/
theorem vertexGaugeFactor_prod_eq_one_of_even_counts (G : FinitePlabicGraph)
    (gB : G.Black → ℤ) (gW : G.White → ℤ)
    (hgB : ∀ b, gB b * gB b = 1) (hgW : ∀ w, gW w * gW w = 1)
    (l : List G.Edge)
    (hevenB : ∀ b : G.Black, Even ((l.map G.blackEndpoint).count b))
    (hevenW : ∀ w : G.White, Even ((l.map G.whiteEndpoint).count w)) :
    (l.map (vertexGaugeFactor G gB gW)).prod = 1 := by
  rw [list_prod_vertexGaugeFactor_split,
      list_prod_pow_eq_one_of_even_count gB hgB _ hevenB,
      list_prod_pow_eq_one_of_even_count gW hgW _ hevenW, one_mul]

end KasteleynDiracGaugeCovariance

section PeriodicU1Holonomy

/-- Unit-modulus condition `z ∈ U(1)` (`star z * z = 1`) in `ℂ`. -/
def IsU1 (z : ℂ) : Prop := star z * z = 1

theorem IsU1.mul_star {z : ℂ} (hz : IsU1 z) : z * star z = 1 := by
  rw [mul_comm]; exact hz

section Ring1D

variable {L : ℕ} [NeZero L]

/-- Forward nearest-neighbor Peierls hopping matrix on the periodic ring `Fin L`. -/
def forwardPeierls1D (u : Fin L → ℂ) : Matrix (Fin L) (Fin L) ℂ :=
  fun i j => if j = i + 1 then u i else 0

/-- Hermitian nearest-neighbor Peierls hopping Hamiltonian on `Fin L`. -/
def peierlsHopping1D (u : Fin L → ℂ) : Matrix (Fin L) (Fin L) ℂ :=
  forwardPeierls1D u + (forwardPeierls1D u).conjTranspose

/-- Diagonal `U(1)` gauge transformation acting on periodic ring link variables. -/
def gaugeTransform1D (g u : Fin L → ℂ) (i : Fin L) : ℂ :=
  g i * u i * star (g (i + 1))

/-- Gauge-invariant closed holonomy (Wilson loop) around the 1D periodic ring `Fin L`. -/
def ringHolonomy (u : Fin L → ℂ) : ℂ :=
  ∏ i : Fin L, u i

theorem peierlsHopping1D_isHermitian (u : Fin L → ℂ) :
    (peierlsHopping1D u).IsHermitian := by
  rw [Matrix.IsHermitian, peierlsHopping1D, Matrix.conjTranspose_add,
      Matrix.conjTranspose_conjTranspose, add_comm]

theorem gaugeTransform1D_isU1 {g u : Fin L → ℂ}
    (hg : ∀ i, IsU1 (g i)) (hu : ∀ i, IsU1 (u i)) (i : Fin L) :
    IsU1 (gaugeTransform1D g u i) := by
  unfold IsU1 gaugeTransform1D
  calc
    star (g i * u i * star (g (i + 1))) * (g i * u i * star (g (i + 1)))
        = (star (g i) * g i) * (star (u i) * u i) * (g (i + 1) * star (g (i + 1))) := by
            simp only [star_mul, star_star]; ring
    _ = 1 := by rw [hg i, hu i, (hg (i + 1)).mul_star, one_mul, mul_one]

theorem forwardPeierls1D_gaugeTransform (g u : Fin L → ℂ) :
    forwardPeierls1D (gaugeTransform1D g u) =
      Matrix.diagonal g * forwardPeierls1D u * (Matrix.diagonal g).conjTranspose := by
  ext i j
  rw [Matrix.diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul]
  dsimp [forwardPeierls1D, gaugeTransform1D]
  split_ifs with h
  · subst h; simp [mul_assoc]
  · simp

/-- Exact unitary conjugation covariance of the 1D periodic Peierls hopping matrix. -/
theorem peierlsHopping1D_gaugeTransform (g u : Fin L → ℂ) :
    peierlsHopping1D (gaugeTransform1D g u) =
      Matrix.diagonal g * peierlsHopping1D u * (Matrix.diagonal g).conjTranspose := by
  unfold peierlsHopping1D
  have h1 := forwardPeierls1D_gaugeTransform g u
  have h2 := congrArg Matrix.conjTranspose h1
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] at h2
  rw [← Matrix.mul_assoc] at h2
  rw [h2, h1]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]

/-- Exact gauge invariance of the closed 1D ring holonomy `∏ i, u i`. -/
theorem ringHolonomy_gaugeTransform {g u : Fin L → ℂ} (hg : ∀ i, IsU1 (g i)) :
    ringHolonomy (gaugeTransform1D g u) = ringHolonomy u := by
  unfold ringHolonomy gaugeTransform1D
  simp_rw [Finset.prod_mul_distrib]
  have hshift : (∏ i : Fin L, star (g (i + 1))) = ∏ i : Fin L, star (g i) :=
    Fintype.prod_equiv (Equiv.addRight (1 : Fin L)) _ _ (fun _ => rfl)
  rw [hshift, mul_assoc, mul_comm (∏ i : Fin L, u i), ← mul_assoc, ← Finset.prod_mul_distrib]
  have hone : (∏ i : Fin L, g i * star (g i)) = 1 := by
    apply Finset.prod_eq_one
    intro i _
    exact (hg i).mul_star
  rw [hone, one_mul]

end Ring1D

section Torus2D

variable {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly]

/-- Forward x-direction Peierls hopping on the 2D torus `Fin Lx × Fin Ly`. -/
def forwardPeierls2DX (ux : Fin Lx × Fin Ly → ℂ) :
    Matrix (Fin Lx × Fin Ly) (Fin Lx × Fin Ly) ℂ :=
  fun p q => if q = (p.1 + 1, p.2) then ux p else 0

/-- Forward y-direction Peierls hopping on the 2D torus `Fin Lx × Fin Ly`. -/
def forwardPeierls2DY (uy : Fin Lx × Fin Ly → ℂ) :
    Matrix (Fin Lx × Fin Ly) (Fin Lx × Fin Ly) ℂ :=
  fun p q => if q = (p.1, p.2 + 1) then uy p else 0

/-- Full 2D Hermitian Peierls lattice hopping operator on `Fin Lx × Fin Ly`. -/
def peierlsHopping2D (ux uy : Fin Lx × Fin Ly → ℂ) :
    Matrix (Fin Lx × Fin Ly) (Fin Lx × Fin Ly) ℂ :=
  forwardPeierls2DX ux + (forwardPeierls2DX ux).conjTranspose +
    (forwardPeierls2DY uy + (forwardPeierls2DY uy).conjTranspose)

def gaugeTransform2DX (g ux : Fin Lx × Fin Ly → ℂ) (p : Fin Lx × Fin Ly) : ℂ :=
  g p * ux p * star (g (p.1 + 1, p.2))

def gaugeTransform2DY (g uy : Fin Lx × Fin Ly → ℂ) (p : Fin Lx × Fin Ly) : ℂ :=
  g p * uy p * star (g (p.1, p.2 + 1))

/-- Oriented Wilson plaquette holonomy around cell `(x, y)` on `Fin Lx × Fin Ly`. -/
def plaquetteFlux (ux uy : Fin Lx × Fin Ly → ℂ) (p : Fin Lx × Fin Ly) : ℂ :=
  ux p * uy (p.1 + 1, p.2) * star (ux (p.1, p.2 + 1)) * star (uy p)

/-- Non-contractible x-cycle holonomy at row `y`. -/
def torusHolonomyX (ux : Fin Lx × Fin Ly → ℂ) (y : Fin Ly) : ℂ :=
  ∏ x : Fin Lx, ux (x, y)

/-- Non-contractible y-cycle holonomy at column `x`. -/
def torusHolonomyY (uy : Fin Lx × Fin Ly → ℂ) (x : Fin Lx) : ℂ :=
  ∏ y : Fin Ly, uy (x, y)

theorem peierlsHopping2D_isHermitian (ux uy : Fin Lx × Fin Ly → ℂ) :
    (peierlsHopping2D ux uy).IsHermitian := by
  rw [Matrix.IsHermitian, peierlsHopping2D, Matrix.conjTranspose_add,
      Matrix.conjTranspose_add, Matrix.conjTranspose_add,
      Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_conjTranspose]
  abel

omit [NeZero Ly] in
private theorem forwardPeierls2DX_gaugeTransform (g ux : Fin Lx × Fin Ly → ℂ) :
    forwardPeierls2DX (gaugeTransform2DX g ux) =
      Matrix.diagonal g * forwardPeierls2DX ux * (Matrix.diagonal g).conjTranspose := by
  ext p q
  rw [Matrix.diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul]
  dsimp [forwardPeierls2DX, gaugeTransform2DX]
  split_ifs with h
  · subst h; simp [mul_assoc]
  · simp

omit [NeZero Lx] in
private theorem forwardPeierls2DY_gaugeTransform (g uy : Fin Lx × Fin Ly → ℂ) :
    forwardPeierls2DY (gaugeTransform2DY g uy) =
      Matrix.diagonal g * forwardPeierls2DY uy * (Matrix.diagonal g).conjTranspose := by
  ext p q
  rw [Matrix.diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul]
  dsimp [forwardPeierls2DY, gaugeTransform2DY]
  split_ifs with h
  · subst h; simp [mul_assoc]
  · simp

/-- Exact unitary conjugation covariance of the 2D torus Peierls hopping Hamiltonian. -/
theorem peierlsHopping2D_gaugeTransform (g ux uy : Fin Lx × Fin Ly → ℂ) :
    peierlsHopping2D (gaugeTransform2DX g ux) (gaugeTransform2DY g uy) =
      Matrix.diagonal g * peierlsHopping2D ux uy * (Matrix.diagonal g).conjTranspose := by
  unfold peierlsHopping2D
  have hx := forwardPeierls2DX_gaugeTransform g ux
  have hy := forwardPeierls2DY_gaugeTransform g uy
  have hxc := congrArg Matrix.conjTranspose hx
  have hyc := congrArg Matrix.conjTranspose hy
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] at hxc hyc
  rw [← Matrix.mul_assoc] at hxc hyc
  rw [hxc, hyc, hx, hy]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]

/-- Exact gauge invariance of every elementary plaquette holonomy on the 2D torus. -/
theorem plaquetteFlux_gaugeTransform {g ux uy : Fin Lx × Fin Ly → ℂ}
    (hg : ∀ p, IsU1 (g p)) (p : Fin Lx × Fin Ly) :
    plaquetteFlux (gaugeTransform2DX g ux) (gaugeTransform2DY g uy) p =
      plaquetteFlux ux uy p := by
  unfold plaquetteFlux gaugeTransform2DX gaugeTransform2DY
  have h1 : g p * star (g p) = 1 := (hg p).mul_star
  have h2 : star (g (p.1 + 1, p.2)) * g (p.1 + 1, p.2) = 1 := hg (p.1 + 1, p.2)
  have h3 : star (g (p.1 + 1, p.2 + 1)) * g (p.1 + 1, p.2 + 1) = 1 := hg (p.1 + 1, p.2 + 1)
  have h4 : g (p.1, p.2 + 1) * star (g (p.1, p.2 + 1)) = 1 := (hg (p.1, p.2 + 1)).mul_star
  calc
    (g p * ux p * star (g (p.1 + 1, p.2))) *
        (g (p.1 + 1, p.2) * uy (p.1 + 1, p.2) * star (g (p.1 + 1, p.2 + 1))) *
        star (g (p.1, p.2 + 1) * ux (p.1, p.2 + 1) * star (g (p.1 + 1, p.2 + 1))) *
        star (g p * uy p * star (g (p.1, p.2 + 1)))
        = (g p * star (g p)) *
          (star (g (p.1 + 1, p.2)) * g (p.1 + 1, p.2)) *
          (star (g (p.1 + 1, p.2 + 1)) * g (p.1 + 1, p.2 + 1)) *
          (g (p.1, p.2 + 1) * star (g (p.1, p.2 + 1))) *
          (ux p * uy (p.1 + 1, p.2) * star (ux (p.1, p.2 + 1)) * star (uy p)) := by
            simp only [star_mul, star_star]; ring
    _ = ux p * uy (p.1 + 1, p.2) * star (ux (p.1, p.2 + 1)) * star (uy p) := by
          rw [h1, h2, h3, h4, one_mul, one_mul, one_mul, one_mul]

omit [NeZero Ly] in
/-- Exact gauge invariance of non-contractible x-cycle holonomies. -/
theorem torusHolonomyX_gaugeTransform {g ux : Fin Lx × Fin Ly → ℂ}
    (hg : ∀ p, IsU1 (g p)) (y : Fin Ly) :
    torusHolonomyX (gaugeTransform2DX g ux) y = torusHolonomyX ux y := by
  unfold torusHolonomyX gaugeTransform2DX
  simp_rw [Finset.prod_mul_distrib]
  have hshift : (∏ x : Fin Lx, star (g (x + 1, y))) = ∏ x : Fin Lx, star (g (x, y)) :=
    Fintype.prod_equiv (Equiv.addRight (1 : Fin Lx)) _ _ (fun _ => rfl)
  rw [hshift, mul_assoc, mul_comm (∏ x : Fin Lx, ux (x, y)), ← mul_assoc,
      ← Finset.prod_mul_distrib]
  have hone : (∏ x : Fin Lx, g (x, y) * star (g (x, y))) = 1 := by
    apply Finset.prod_eq_one
    intro x _
    exact (hg (x, y)).mul_star
  rw [hone, one_mul]

omit [NeZero Lx] in
/-- Exact gauge invariance of non-contractible y-cycle holonomies. -/
theorem torusHolonomyY_gaugeTransform {g uy : Fin Lx × Fin Ly → ℂ}
    (hg : ∀ p, IsU1 (g p)) (x : Fin Lx) :
    torusHolonomyY (gaugeTransform2DY g uy) x = torusHolonomyY uy x := by
  unfold torusHolonomyY gaugeTransform2DY
  simp_rw [Finset.prod_mul_distrib]
  have hshift : (∏ y : Fin Ly, star (g (x, y + 1))) = ∏ y : Fin Ly, star (g (x, y)) :=
    Fintype.prod_equiv (Equiv.addRight (1 : Fin Ly)) _ _ (fun _ => rfl)
  rw [hshift, mul_assoc, mul_comm (∏ y : Fin Ly, uy (x, y)), ← mul_assoc,
      ← Finset.prod_mul_distrib]
  have hone : (∏ y : Fin Ly, g (x, y) * star (g (x, y))) = 1 := by
    apply Finset.prod_eq_one
    intro y _
    exact (hg (x, y)).mul_star
  rw [hone, one_mul]

end Torus2D

end PeriodicU1Holonomy

end InfoGeometry.Canonical.PlabicDiracGaugeAndHolonomyBridge
