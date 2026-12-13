import Mathlib
import InfoGeometry.Algebra.FiniteSpinAlgebra
import InfoGeometry.Algebra.ZornMatrix

/-!
# Topological chiral soldering on the native Zorn carrier

This owner equips the native algebraic `ZornMatrix ℂ` carrier with its
coordinate topology and proves continuity of native multiplication and of
the soldering evaluation `(X,S) ↦ leftMulOp X S`.  It introduces no second
Zorn carrier and makes no analytic completion claim.
-/

namespace InfoGeometry.Topology.ChiralSolderingTopological

open InfoGeometry.Algebra
open InfoGeometry.Algebra.ZornMatrix

noncomputable section

abbrev Zorn := InfoGeometry.Algebra.ZornMatrix ℂ

instance zornTopologicalSpace : TopologicalSpace Zorn :=
  TopologicalSpace.induced (ZornMatrix.coordEquiv (R := ℂ)) inferInstance

theorem continuous_zorn_coordEquiv :
    Continuous (ZornMatrix.coordEquiv (R := ℂ) : Zorn → _ ) :=
  continuous_induced_dom

theorem continuous_zorn_a : Continuous (fun X : Zorn => X.a) := by
  exact continuous_fst.comp continuous_zorn_coordEquiv

theorem continuous_zorn_v : Continuous (fun X : Zorn => X.v) := by
  exact continuous_fst.comp (continuous_snd.comp continuous_zorn_coordEquiv)

theorem continuous_zorn_w : Continuous (fun X : Zorn => X.w) := by
  exact continuous_fst.comp (continuous_snd.comp
    (continuous_snd.comp continuous_zorn_coordEquiv))

theorem continuous_zorn_b : Continuous (fun X : Zorn => X.b) := by
  exact continuous_snd.comp (continuous_snd.comp
    (continuous_snd.comp continuous_zorn_coordEquiv))

private theorem continuous_vec3_dot :
    Continuous (fun p : (Fin 3 → ℂ) × (Fin 3 → ℂ) =>
      Vec3.dot p.1 p.2) := by
  unfold Vec3.dot
  fun_prop

private theorem continuous_vec3_cross :
    Continuous (fun p : (Fin 3 → ℂ) × (Fin 3 → ℂ) =>
      Vec3.cross p.1 p.2) := by
  unfold Vec3.cross
  apply continuous_pi
  intro i
  fin_cases i
  · change Continuous (fun p : (Fin 3 → ℂ) × (Fin 3 → ℂ) =>
      p.1 1 * p.2 2 - p.1 2 * p.2 1)
    fun_prop
  · change Continuous (fun p : (Fin 3 → ℂ) × (Fin 3 → ℂ) =>
      p.1 2 * p.2 0 - p.1 0 * p.2 2)
    fun_prop
  · change Continuous (fun p : (Fin 3 → ℂ) × (Fin 3 → ℂ) =>
      p.1 0 * p.2 1 - p.1 1 * p.2 0)
    fun_prop

private theorem continuous_vec3_add :
    Continuous (fun p : (Fin 3 → ℂ) × (Fin 3 → ℂ) =>
      Vec3.add p.1 p.2) := by
  apply continuous_pi
  intro i
  fin_cases i <;>
    change Continuous (fun p : (Fin 3 → ℂ) × (Fin 3 → ℂ) =>
      p.1 _ + p.2 _)
  all_goals fun_prop

private theorem continuous_vec3_sub :
    Continuous (fun p : (Fin 3 → ℂ) × (Fin 3 → ℂ) =>
      Vec3.sub p.1 p.2) := by
  apply continuous_pi
  intro i
  fin_cases i <;>
    change Continuous (fun p : (Fin 3 → ℂ) × (Fin 3 → ℂ) =>
      p.1 _ - p.2 _)
  all_goals fun_prop

private theorem continuous_vec3_smul :
    Continuous (fun p : ℂ × (Fin 3 → ℂ) =>
      Vec3.smul p.1 p.2) := by
  apply continuous_pi
  intro i
  fin_cases i <;>
    change Continuous (fun p : ℂ × (Fin 3 → ℂ) => p.1 * p.2 _)
  all_goals fun_prop

private theorem continuous_coordMul_1 :
    Continuous (fun p : ZornMatrix.Coord ℂ × ZornMatrix.Coord ℂ =>
      p.1.1 * p.2.1 + Vec3.dot p.1.2.1 p.2.2.2.1) := by
  unfold Vec3.dot
  fun_prop

private theorem continuous_coordMul_2 :
    Continuous (fun p : ZornMatrix.Coord ℂ × ZornMatrix.Coord ℂ =>
      Vec3.sub (Vec3.add (Vec3.smul p.1.1 p.2.2.1) (Vec3.smul p.2.2.2.2 p.1.2.1))
        (Vec3.cross p.1.2.2.1 p.2.2.2.1)) := by
  apply continuous_pi
  intro i
  fin_cases i <;>
    simp only [Vec3.sub, Vec3.add, Vec3.smul, Vec3.cross,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
    fun_prop

private theorem continuous_coordMul_3 :
    Continuous (fun p : ZornMatrix.Coord ℂ × ZornMatrix.Coord ℂ =>
      Vec3.add (Vec3.add (Vec3.smul p.2.1 p.1.2.2.1) (Vec3.smul p.1.2.2.2 p.2.2.2.1))
        (Vec3.cross p.1.2.1 p.2.2.1)) := by
  apply continuous_pi
  intro i
  fin_cases i <;>
    simp only [Vec3.add, Vec3.smul, Vec3.cross,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
    fun_prop

private theorem continuous_coordMul_4 :
    Continuous (fun p : ZornMatrix.Coord ℂ × ZornMatrix.Coord ℂ =>
      Vec3.dot p.1.2.2.1 p.2.2.1 + p.1.2.2.2 * p.2.2.2.2) := by
  unfold Vec3.dot
  fun_prop

private def coordMul' (p : ZornMatrix.Coord ℂ × ZornMatrix.Coord ℂ) : ZornMatrix.Coord ℂ :=
  (p.1.1 * p.2.1 + Vec3.dot p.1.2.1 p.2.2.2.1,
    Vec3.sub (Vec3.add (Vec3.smul p.1.1 p.2.2.1) (Vec3.smul p.2.2.2.2 p.1.2.1))
      (Vec3.cross p.1.2.2.1 p.2.2.2.1),
    Vec3.add (Vec3.add (Vec3.smul p.2.1 p.1.2.2.1) (Vec3.smul p.1.2.2.2 p.2.2.2.1))
      (Vec3.cross p.1.2.1 p.2.2.1),
    Vec3.dot p.1.2.2.1 p.2.2.1 + p.1.2.2.2 * p.2.2.2.2)

private theorem continuous_coordMul' : Continuous coordMul' :=
  continuous_coordMul_1.prodMk
    (continuous_coordMul_2.prodMk (continuous_coordMul_3.prodMk continuous_coordMul_4))

private theorem coordEquiv_mul (X Y : Zorn) :
    ZornMatrix.coordEquiv (X * Y) =
      coordMul' (ZornMatrix.coordEquiv X, ZornMatrix.coordEquiv Y) := rfl

theorem continuous_zorn_mul :
    Continuous (fun p : Zorn × Zorn => p.1 * p.2) := by
  apply continuous_induced_rng.mpr
  change Continuous (fun p : Zorn × Zorn => ZornMatrix.coordEquiv (p.1 * p.2))
  simp_rw [coordEquiv_mul]
  exact continuous_coordMul'.comp
    ((continuous_zorn_coordEquiv.comp continuous_fst).prodMk
      (continuous_zorn_coordEquiv.comp continuous_snd))

theorem continuous_chiral_soldering_evaluation :
    Continuous (fun p : Zorn × Zorn =>
      p.1 * p.2) := by
  exact continuous_zorn_mul

theorem continuous_zorn_add :
    Continuous (fun p : Zorn × Zorn => p.1 + p.2) := by
  apply continuous_induced_rng.mpr
  change Continuous (fun p : Zorn × Zorn =>
    ZornMatrix.coordEquiv (p.1 + p.2))
  simp only [ZornMatrix.coordEquiv, ZornMatrix.add]
  change Continuous (fun p : Zorn × Zorn =>
    (p.1.a + p.2.a, Vec3.add p.1.v p.2.v,
      Vec3.add p.1.w p.2.w, p.1.b + p.2.b))
  exact (continuous_zorn_a.comp continuous_fst).add
      (continuous_zorn_a.comp continuous_snd) |>.prodMk
    ((continuous_vec3_add.comp
      ((continuous_zorn_v.comp continuous_fst).prodMk
        (continuous_zorn_v.comp continuous_snd))).prodMk
      ((continuous_vec3_add.comp
        ((continuous_zorn_w.comp continuous_fst).prodMk
          (continuous_zorn_w.comp continuous_snd))).prodMk
        ((continuous_zorn_b.comp continuous_fst).add
          (continuous_zorn_b.comp continuous_snd))))

/-- The native trace is a continuous scalar readout. -/
theorem continuous_zornTrace :
    Continuous (fun X : Zorn => ZornMatrix.zornTrace X) := by
  change Continuous (fun X : Zorn => X.a + X.b)
  convert continuous_zorn_a.add continuous_zorn_b using 1

/-- The native quadratic norm is a continuous scalar readout. -/
theorem continuous_zornNorm :
    Continuous (fun X : Zorn => ZornMatrix.zornNorm X) := by
  have hab : Continuous (fun X : Zorn => X.a * X.b) :=
    continuous_zorn_a.mul continuous_zorn_b
  have hvw : Continuous (fun X : Zorn => Vec3.dot X.v X.w) :=
    continuous_vec3_dot.comp (continuous_zorn_v.prodMk continuous_zorn_w)
  change Continuous (fun X : Zorn => X.a * X.b - Vec3.dot X.v X.w)
  convert hab.sub hvw using 1

/-! ### Associator data of the operator lift -/

/-- The two parenthesizations of a native Zorn triple, kept separate because
the carrier is nonassociative. -/
def zornAssociatorPair (X Y Z : Zorn) : Zorn × Zorn :=
  ((X * Y) * Z, X * (Y * Z))

private theorem continuous_zorn_left_assoc :
    Continuous (fun p : Zorn × Zorn × Zorn => (p.1 * p.2.1) * p.2.2) := by
  apply continuous_induced_rng.mpr
  change Continuous (fun p : Zorn × Zorn × Zorn => ZornMatrix.coordEquiv ((p.1 * p.2.1) * p.2.2))
  simp_rw [coordEquiv_mul]
  have h1 : Continuous (fun p : Zorn × Zorn × Zorn =>
      coordMul' (ZornMatrix.coordEquiv p.1, ZornMatrix.coordEquiv p.2.1)) :=
    continuous_coordMul'.comp
      ((continuous_zorn_coordEquiv.comp continuous_fst).prodMk
        (continuous_zorn_coordEquiv.comp (continuous_fst.comp continuous_snd)))
  exact continuous_coordMul'.comp
    (h1.prodMk (continuous_zorn_coordEquiv.comp (continuous_snd.comp continuous_snd)))

private theorem continuous_zorn_right_assoc :
    Continuous (fun p : Zorn × Zorn × Zorn => p.1 * (p.2.1 * p.2.2)) := by
  apply continuous_induced_rng.mpr
  change Continuous (fun p : Zorn × Zorn × Zorn => ZornMatrix.coordEquiv (p.1 * (p.2.1 * p.2.2)))
  simp_rw [coordEquiv_mul]
  have h2 : Continuous (fun p : Zorn × Zorn × Zorn =>
      coordMul' (ZornMatrix.coordEquiv p.2.1, ZornMatrix.coordEquiv p.2.2)) :=
    continuous_coordMul'.comp
      ((continuous_zorn_coordEquiv.comp (continuous_fst.comp continuous_snd)).prodMk
        (continuous_zorn_coordEquiv.comp (continuous_snd.comp continuous_snd)))
  exact continuous_coordMul'.comp
    ((continuous_zorn_coordEquiv.comp continuous_fst).prodMk h2)

theorem continuous_zornAssociatorPair :
    Continuous (fun p : Zorn × Zorn × Zorn =>
      zornAssociatorPair p.1 p.2.1 p.2.2) := by
  unfold zornAssociatorPair
  exact continuous_zorn_left_assoc.prodMk continuous_zorn_right_assoc

end
end InfoGeometry.Topology.ChiralSolderingTopological
