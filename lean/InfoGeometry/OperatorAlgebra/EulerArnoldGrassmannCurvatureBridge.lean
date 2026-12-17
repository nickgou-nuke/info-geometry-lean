module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.Star.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Euler-Arnold vs. Grassmannian Metriplectic Geodesic and Curvature Sign-Flip Bridge

Authors: InfoGeometry Engine Contributors

Formalizes:
1. Symmetric Cartan decomposition `(k, m)` at any idempotent `R * R = R` in an arbitrary
   associative ring `A`: diagonal vertical stabilizer `k` (`R * X = X * R`) and off-diagonal
   horizontal tangent space `m` (`R * Y + Y * R = Y`), together with the symmetric-space
   bracket laws `[k, k] ⊆ k`, `[k, m] ⊆ m`, and `[m, m] ⊆ k`.
2. Curvature sign flip between the compact Grassmannian / Euler-Arnold unitary sector
   (skew-adjoint tangents `star X = -X`, non-negative sectional numerator `+‖[X, Y]‖² ≥ 0`)
   and the noncompact positive-cone / dual symmetric space (either dual curvature sign
   `noncompactCurv`, or self-adjoint tangents `star X = X` with `symmCurv = -‖[X, Y]‖² ≤ 0`).
3. Horizontal preservation and energy conservation / dissipation for Euler-Arnold geodesic
   precession vs. metriplectic / Navier-Stokes double-bracket viscous relaxation at `R`.
-/

namespace InfoGeometry.OperatorAlgebra.EulerArnoldGrassmannCurvatureBridge

section CartanSplit

variable {A : Type*} [Ring A]

/-- Lie commutator bracket `[X, Y] = X * Y - Y * X`. -/
def commBr (X Y : A) : A := X * Y - Y * X

/-- Vertical stabilizer subspace `k`: operators commuting with the idempotent `R`. -/
def isCartanVert (R X : A) : Prop := R * X = X * R

/-- Horizontal tangent subspace `m = T_R Gr`: first-order idempotent variation `R Y + Y R = Y`. -/
def isCartanHoriz (R Y : A) : Prop := R * Y + Y * R = Y

/-- Cartan vertical projection `P_k(X) = R X R + (1 - R) X (1 - R)`. -/
def cartanVert (R X : A) : A := R * X * R + (1 - R) * X * (1 - R)

/-- Cartan horizontal projection `P_m(X) = R X (1 - R) + (1 - R) X R`. -/
def cartanHoriz (R X : A) : A := R * X * (1 - R) + (1 - R) * X * R

theorem cartan_split_sum (R X : A) : cartanVert R X + cartanHoriz R X = X := by
  dsimp [cartanVert, cartanHoriz]
  noncomm_ring

theorem idem_mul_comp {R : A} (hR : R * R = R) : R * (1 - R) = 0 := by
  calc R * (1 - R) = R - R * R := by noncomm_ring
  _ = 0 := by rw [hR, sub_self]

theorem comp_mul_idem {R : A} (hR : R * R = R) : (1 - R) * R = 0 := by
  calc (1 - R) * R = R - R * R := by noncomm_ring
  _ = 0 := by rw [hR, sub_self]

theorem cartanVert_comm_R {R : A} (hR : R * R = R) (X : A) :
    isCartanVert R (cartanVert R X) := by
  dsimp [isCartanVert, cartanVert]
  have h1 : R * (R * X * R) = R * X * R := by
    calc R * (R * X * R) = (R * R) * X * R := by simp only [mul_assoc]
    _ = R * X * R := by rw [hR]
  have h2 : R * ((1 - R) * X * (1 - R)) = 0 := by
    calc R * ((1 - R) * X * (1 - R)) = (R * (1 - R)) * X * (1 - R) := by simp only [mul_assoc]
    _ = 0 := by rw [idem_mul_comp hR, zero_mul, zero_mul]
  have h3 : (R * X * R) * R = R * X * R := by
    calc (R * X * R) * R = R * X * (R * R) := by simp only [mul_assoc]
    _ = R * X * R := by rw [hR]
  have h4 : ((1 - R) * X * (1 - R)) * R = 0 := by
    calc ((1 - R) * X * (1 - R)) * R = (1 - R) * X * ((1 - R) * R) := by simp only [mul_assoc]
    _ = 0 := by rw [comp_mul_idem hR, mul_zero]
  rw [mul_add, add_mul, h1, h2, h3, h4, add_zero]

theorem cartanHoriz_tangent_R {R : A} (hR : R * R = R) (Y : A) :
    isCartanHoriz R (cartanHoriz R Y) := by
  dsimp [isCartanHoriz, cartanHoriz]
  have h1 : R * (R * Y * (1 - R)) = R * Y * (1 - R) := by
    calc R * (R * Y * (1 - R)) = (R * R) * Y * (1 - R) := by simp only [mul_assoc]
    _ = R * Y * (1 - R) := by rw [hR]
  have h2 : R * ((1 - R) * Y * R) = 0 := by
    calc R * ((1 - R) * Y * R) = (R * (1 - R)) * Y * R := by simp only [mul_assoc]
    _ = 0 := by rw [idem_mul_comp hR, zero_mul, zero_mul]
  have h3 : (R * Y * (1 - R)) * R = 0 := by
    calc (R * Y * (1 - R)) * R = R * Y * ((1 - R) * R) := by simp only [mul_assoc]
    _ = 0 := by rw [comp_mul_idem hR, mul_zero]
  have h4 : ((1 - R) * Y * R) * R = (1 - R) * Y * R := by
    calc ((1 - R) * Y * R) * R = (1 - R) * Y * (R * R) := by simp only [mul_assoc]
    _ = (1 - R) * Y * R := by rw [hR]
  rw [mul_add, add_mul, h1, h2, h3, h4, add_zero, zero_add]

theorem cartan_bracket_kk {R K₁ K₂ : A}
    (h1 : isCartanVert R K₁) (h2 : isCartanVert R K₂) :
    isCartanVert R (commBr K₁ K₂) := by
  dsimp [isCartanVert] at h1 h2 ⊢
  dsimp [commBr]
  calc R * (K₁ * K₂ - K₂ * K₁)
      = (R * K₁) * K₂ - (R * K₂) * K₁ := by noncomm_ring
  _ = (K₁ * R) * K₂ - (K₂ * R) * K₁ := by rw [h1, h2]
  _ = K₁ * (R * K₂) - K₂ * (R * K₁) := by simp only [mul_assoc]
  _ = K₁ * (K₂ * R) - K₂ * (K₁ * R) := by rw [h1, h2]
  _ = (K₁ * K₂ - K₂ * K₁) * R := by noncomm_ring

theorem cartan_bracket_km {R K M : A}
    (hK : isCartanVert R K) (hM : isCartanHoriz R M) :
    isCartanHoriz R (commBr K M) := by
  dsimp [isCartanVert] at hK
  dsimp [isCartanHoriz] at hM ⊢
  dsimp [commBr]
  calc R * (K * M - M * K) + (K * M - M * K) * R
      = (R * K) * M - (R * M) * K + K * (M * R) - M * (K * R) := by noncomm_ring
  _ = (K * R) * M - (R * M) * K + K * (M * R) - M * (R * K) := by rw [hK]
  _ = K * (R * M + M * R) - (R * M + M * R) * K := by noncomm_ring
  _ = K * M - M * K := by rw [hM]

theorem cartan_bracket_mm {R X Y : A}
    (hX : isCartanHoriz R X) (hY : isCartanHoriz R Y) :
    isCartanVert R (commBr X Y) := by
  dsimp [isCartanHoriz] at hX hY
  dsimp [isCartanVert, commBr]
  have hRX : R * X = X - X * R := eq_sub_of_add_eq hX
  have hRY : R * Y = Y - Y * R := eq_sub_of_add_eq hY
  calc R * (X * Y - Y * X)
      = (R * X) * Y - (R * Y) * X := by noncomm_ring
  _ = (X - X * R) * Y - (Y - Y * R) * X := by rw [hRX, hRY]
  _ = X * Y - X * (R * Y) - Y * X + Y * (R * X) := by noncomm_ring
  _ = X * Y - X * (Y - Y * R) - Y * X + Y * (X - X * R) := by rw [hRX, hRY]
  _ = (X * Y - Y * X) * R := by noncomm_ring

end CartanSplit

section CurvatureSignFlip

variable {A : Type*} [Ring A] [StarRing A]

/-- Trace-like real functional on a `StarRing A`. -/
structure StarTrace (A : Type*) [Ring A] [StarRing A] where
  toFun : A → ℝ
  map_add' : ∀ a b : A, toFun (a + b) = toFun a + toFun b
  map_neg' : ∀ a : A, toFun (-a) = -toFun a
  map_mul_comm' : ∀ a b : A, toFun (a * b) = toFun (b * a)
  star_sq_nonneg' : ∀ a : A, 0 ≤ toFun (star a * a)

namespace StarTrace

variable (τ : StarTrace A)

theorem map_sub (a b : A) : τ.toFun (a - b) = τ.toFun a - τ.toFun b := by
  rw [sub_eq_add_neg, τ.map_add', τ.map_neg', ← sub_eq_add_neg]

theorem map_mul_comm (a b : A) : τ.toFun (a * b) = τ.toFun (b * a) :=
  τ.map_mul_comm' a b

theorem star_sq_nonneg (a : A) : 0 ≤ τ.toFun (star a * a) :=
  τ.star_sq_nonneg' a

end StarTrace

/-- Frobenius inner product induced by `τ`: `⟨X, Y⟩_τ = τ (star X * Y)`. -/
def frobInner (τ : StarTrace A) (X Y : A) : ℝ := τ.toFun (star X * Y)

/-- Squared Frobenius norm induced by `τ`: `‖X‖_τ² = τ (star X * X)`. -/
def normSq (τ : StarTrace A) (X : A) : ℝ := τ.toFun (star X * X)

theorem normSq_nonneg (τ : StarTrace A) (X : A) : 0 ≤ normSq τ X :=
  τ.star_sq_nonneg X

/-- Compact symmetric-space sectional curvature numerator:
    `⟨R(X, Y)Y, X⟩_τ = - ⟨[[X, Y], Y], X⟩_τ`. -/
def symmCurv (τ : StarTrace A) (X Y : A) : ℝ :=
  -frobInner τ (commBr (commBr X Y) Y) X

/-- Noncompact dual symmetric-space sectional curvature numerator:
    `⟨R_nc(X, Y)Y, X⟩_τ = + ⟨[[X, Y], Y], X⟩_τ`. -/
def noncompactCurv (τ : StarTrace A) (X Y : A) : ℝ :=
  frobInner τ (commBr (commBr X Y) Y) X

private theorem star_commBr_of_skew {X Y : A} (hX : star X = -X) (hY : star Y = -Y) :
    star (commBr X Y) = -commBr X Y := by
  dsimp [commBr]
  rw [star_sub, star_mul, star_mul, hX, hY]
  noncomm_ring

private theorem star_commBr_of_self {X Y : A} (hX : star X = X) (hY : star Y = Y) :
    star (commBr X Y) = -commBr X Y := by
  dsimp [commBr]
  rw [star_sub, star_mul, star_mul, hX, hY]
  noncomm_ring

private theorem trace_double_comm_eq (τ : StarTrace A) (X Y : A) :
    τ.toFun (commBr (commBr X Y) Y * X) = -τ.toFun (commBr X Y * commBr X Y) := by
  dsimp [commBr]
  have h1 : (X * Y - Y * X) * Y - Y * (X * Y - Y * X) =
      (X * Y - Y * X) * Y - Y * (X * Y - Y * X) := rfl
  rw [sub_mul]
  rw [τ.map_sub]
  have hcyc : τ.toFun (Y * (X * Y - Y * X) * X) = τ.toFun ((X * Y - Y * X) * (X * Y)) := by
    calc τ.toFun (Y * (X * Y - Y * X) * X)
        = τ.toFun (Y * ((X * Y - Y * X) * X)) := by rw [mul_assoc]
    _ = τ.toFun (((X * Y - Y * X) * X) * Y) := τ.map_mul_comm _ _
    _ = τ.toFun ((X * Y - Y * X) * (X * Y)) := by rw [mul_assoc]
  have hassoc : τ.toFun ((X * Y - Y * X) * Y * X) = τ.toFun ((X * Y - Y * X) * (Y * X)) := by
    rw [mul_assoc]
  rw [hassoc, hcyc, ← τ.map_sub]
  have halg : (X * Y - Y * X) * (Y * X) - (X * Y - Y * X) * (X * Y) =
      -((X * Y - Y * X) * (X * Y - Y * X)) := by noncomm_ring
  rw [halg, τ.map_neg']

/-- Compact Grassmannian / Euler-Arnold unitary curvature formula (skew-adjoint tangents):
    `symmCurv τ X Y = +‖[X, Y]‖_τ²`. -/
theorem compact_grassmann_curv_eq_norm_sq (τ : StarTrace A) {X Y : A}
    (hX : star X = -X) (hY : star Y = -Y) :
    symmCurv τ X Y = normSq τ (commBr X Y) := by
  have hXY : star (commBr X Y) = -commBr X Y := star_commBr_of_skew hX hY
  have h2 : star (commBr (commBr X Y) Y) = -commBr (commBr X Y) Y :=
    star_commBr_of_skew hXY hY
  dsimp [symmCurv, frobInner, normSq]
  rw [h2, neg_mul, τ.map_neg', neg_neg, trace_double_comm_eq]
  have hnorm : τ.toFun (-(commBr X Y * commBr X Y)) = -τ.toFun (commBr X Y * commBr X Y) :=
    τ.map_neg' _
  rw [hXY, neg_mul, τ.map_neg']

/-- Noncompact dual curvature formula (skew-adjoint tangents with dual sign):
    `noncompactCurv τ X Y = -‖[X, Y]‖_τ²`. -/
theorem noncompact_cone_curv_eq_neg_norm_sq (τ : StarTrace A) {X Y : A}
    (hX : star X = -X) (hY : star Y = -Y) :
    noncompactCurv τ X Y = -normSq τ (commBr X Y) := by
  have h := compact_grassmann_curv_eq_norm_sq τ hX hY
  dsimp [symmCurv] at h
  dsimp [noncompactCurv]
  linarith

/-- Self-adjoint positive-cone tangent curvature formula under the universal formula `symmCurv`:
    flipping tangents from skew-adjoint (`u(n)`) to self-adjoint (`Herm(n) = T_I P_+`)
    flips the sign directly: `symmCurv τ X Y = -‖[X, Y]‖_τ²`. -/
theorem selfAdjoint_symmCurv_eq_neg_norm_sq (τ : StarTrace A) {X Y : A}
    (hX : star X = X) (hY : star Y = Y) :
    symmCurv τ X Y = -normSq τ (commBr X Y) := by
  have hXY : star (commBr X Y) = -commBr X Y := star_commBr_of_self hX hY
  have h2 : star (commBr (commBr X Y) Y) = commBr (commBr X Y) Y := by
    change star (commBr X Y * Y - Y * commBr X Y) = commBr X Y * Y - Y * commBr X Y
    rw [star_sub, star_mul, star_mul, hXY, hY]
    noncomm_ring
  dsimp [symmCurv, frobInner, normSq]
  rw [h2, trace_double_comm_eq, hXY, neg_mul, τ.map_neg', neg_neg]

theorem compact_grassmann_curv_nonneg (τ : StarTrace A) {X Y : A}
    (hX : star X = -X) (hY : star Y = -Y) :
    0 ≤ symmCurv τ X Y := by
  rw [compact_grassmann_curv_eq_norm_sq τ hX hY]
  exact normSq_nonneg τ (commBr X Y)

theorem noncompact_cone_curv_nonpos (τ : StarTrace A) {X Y : A}
    (hX : star X = -X) (hY : star Y = -Y) :
    noncompactCurv τ X Y ≤ 0 := by
  rw [noncompact_cone_curv_eq_neg_norm_sq τ hX hY]
  have h0 := normSq_nonneg τ (commBr X Y)
  linarith

end CurvatureSignFlip

section MetriplecticFlows

variable {A : Type*} [Ring A]

/-- Conservative Euler-Arnold / Madelung precession vector field at `R`: `Ṙ_EA = [Ω, R]`. -/
def eulerArnoldFlow (R Ω : A) : A := commBr Ω R

/-- Metriplectic / Navier-Stokes double-bracket dissipative flow at `R`:
    `Ṙ_NS = [Ω, R] - [R, [R, E]]`. -/
def navierStokesFlow (R Ω E : A) : A := commBr Ω R - commBr R (commBr R E)

theorem commBr_self_in_horiz {R : A} (hR : R * R = R) (X : A) :
    isCartanHoriz R (commBr X R) := by
  dsimp [isCartanHoriz, commBr]
  calc R * (X * R - R * X) + (X * R - R * X) * R
      = R * X * R - (R * R) * X + X * (R * R) - R * X * R := by noncomm_ring
  _ = X * R - R * X := by rw [hR]; noncomm_ring

theorem eulerArnoldFlow_in_horiz {R : A} (hR : R * R = R) (Ω : A) :
    isCartanHoriz R (eulerArnoldFlow R Ω) :=
  commBr_self_in_horiz hR Ω

theorem navierStokesFlow_in_horiz {R : A} (hR : R * R = R) (Ω E : A) :
    isCartanHoriz R (navierStokesFlow R Ω E) := by
  dsimp [isCartanHoriz, navierStokesFlow]
  have h1 : R * commBr Ω R + commBr Ω R * R = commBr Ω R :=
    eulerArnoldFlow_in_horiz hR Ω
  have h2_raw : isCartanHoriz R (commBr (commBr R E) R) :=
    commBr_self_in_horiz hR (commBr R E)
  have hneg : commBr R (commBr R E) = -commBr (commBr R E) R := by
    dsimp [commBr]; noncomm_ring
  have h2 : R * commBr R (commBr R E) + commBr R (commBr R E) * R = commBr R (commBr R E) := by
    rw [hneg]
    dsimp [isCartanHoriz] at h2_raw
    calc R * -commBr (commBr R E) R + -commBr (commBr R E) R * R
        = -(R * commBr (commBr R E) R + commBr (commBr R E) R * R) := by noncomm_ring
    _ = -commBr (commBr R E) R := by rw [h2_raw]
  calc R * (commBr Ω R - commBr R (commBr R E)) +
        (commBr Ω R - commBr R (commBr R E)) * R
      = (R * commBr Ω R + commBr Ω R * R) -
          (R * commBr R (commBr R E) + commBr R (commBr R E) * R) := by noncomm_ring
  _ = commBr Ω R - commBr R (commBr R E) := by rw [h1, h2]

theorem eulerArnoldFlow_energy_conserved {A : Type*} [Ring A] [StarRing A]
    (τ : StarTrace A) (R Ω : A) :
    τ.toFun (Ω * eulerArnoldFlow R Ω) = 0 := by
  dsimp [eulerArnoldFlow, commBr]
  rw [mul_sub, τ.map_sub]
  have hcyc : τ.toFun (Ω * (R * Ω)) = τ.toFun (Ω * (Ω * R)) := by
    calc τ.toFun (Ω * (R * Ω))
        = τ.toFun ((R * Ω) * Ω) := τ.map_mul_comm _ _
    _ = τ.toFun (R * (Ω * Ω)) := by rw [mul_assoc]
    _ = τ.toFun ((Ω * Ω) * R) := τ.map_mul_comm _ _
    _ = τ.toFun (Ω * (Ω * R)) := by rw [mul_assoc]
  rw [hcyc, sub_self]

theorem trace_bracket_orthogonal {A : Type*} [Ring A] [StarRing A]
    (τ : StarTrace A) {R Ω E : A} (hcomm : commBr E Ω = 0) :
    τ.toFun (E * commBr Ω R) = 0 := by
  dsimp [commBr] at hcomm ⊢
  rw [mul_sub, τ.map_sub]
  have hcyc : τ.toFun (E * (R * Ω)) = τ.toFun (Ω * E * R) := by
    calc τ.toFun (E * (R * Ω))
        = τ.toFun ((E * R) * Ω) := by rw [mul_assoc]
    _ = τ.toFun (Ω * (E * R)) := τ.map_mul_comm _ _
    _ = τ.toFun (Ω * E * R) := by rw [← mul_assoc]
  rw [hcyc, ← mul_assoc, ← τ.map_sub]
  have halg : E * Ω * R - Ω * E * R = (E * Ω - Ω * E) * R := by noncomm_ring
  rw [halg, hcomm, zero_mul]
  have hz : τ.toFun (0 : A) = 0 := by
    have h0 := τ.map_sub (0 : A) 0
    rw [sub_self] at h0
    linarith
  exact hz

theorem navierStokesFlow_energy_nonincreasing {A : Type*} [Ring A] [StarRing A]
    (τ : StarTrace A) {R Ω E : A}
    (hR : star R = R) (hE : star E = E) (hcomm : commBr E Ω = 0) :
    τ.toFun (E * navierStokesFlow R Ω E) ≤ 0 := by
  dsimp [navierStokesFlow]
  rw [mul_sub, τ.map_sub, trace_bracket_orthogonal τ hcomm, zero_sub]
  have hdouble : τ.toFun (E * commBr R (commBr R E)) = normSq τ (commBr R E) := by
    dsimp [commBr, normSq]
    rw [mul_sub, τ.map_sub]
    have h1 : τ.toFun (E * (R * (R * E - E * R))) = τ.toFun ((E * R) * (R * E - E * R)) := by
      rw [mul_assoc]
    have h2 : τ.toFun (E * ((R * E - E * R) * R)) = τ.toFun ((R * E) * (R * E - E * R)) := by
      calc τ.toFun (E * ((R * E - E * R) * R))
          = τ.toFun ((E * (R * E - E * R)) * R) := by rw [mul_assoc]
      _ = τ.toFun (R * (E * (R * E - E * R))) := τ.map_mul_comm _ _
      _ = τ.toFun ((R * E) * (R * E - E * R)) := by rw [← mul_assoc]
    rw [h1, h2, ← τ.map_sub]
    have halg : (E * R) * (R * E - E * R) - (R * E) * (R * E - E * R) =
        -(R * E - E * R) * (R * E - E * R) := by noncomm_ring
    have hstar : star (R * E - E * R) = -(R * E - E * R) := by
      rw [star_sub, star_mul, star_mul, hR, hE]
      noncomm_ring
    rw [halg, ← hstar]
  rw [hdouble]
  have h0 := normSq_nonneg τ (commBr R E)
  linarith

end MetriplecticFlows

end InfoGeometry.OperatorAlgebra.EulerArnoldGrassmannCurvatureBridge
