/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.AlbertCayleyDickson
import Mathlib.Tactic

set_option autoImplicit false

/-!
# Epistemic poset: Krein-twisted Cayley--Dickson doubling over `Block2 A`

This module builds the bridge layer described in the epistemic-compiler
formalization on top of the existing owner
`InfoGeometry.Canonical.AlbertCayleyDickson`:

* `Block2 A` is the associative $2\times2$ Peirce block carrier, with
  `gradeEps`, `projEven`/`projOdd`, `sheetSwap`, `bivectorK`, `lateralShift`,
  `chiralDiag`, `blockStar` (conjugate transpose) and `kreinAdj u`
  (`M ↦ K_u⁻¹ M† K_u` for the self-adjoint unit `u`).  At `u = -1`,
  `kreinAdj` is exactly the Koszul-signed star `gradeEps ∘ blockStar`.
* The nonassociative side is the existing owner product
  `AlbertStep.mulKrein Ω (p,q)(r,s) = (p*r + s* * Ω * q, s*p + q*r*)`
  (operator twist `Ω` sandwiched in the middle, no centrality assumed),
  with involution `AlbertStep.conj (p,q) = (p*, -q)`.
* Congruence-cocycle lifts: a star-algebra equivalence `φ` together with
  `u` satisfying the Krein congruence `u* * ΩB * u = φ ΩA` lifts to
  `(p,q) ↦ (φ p, u * φ q)` preserving `mulKrein`, composition included
  (`liftCD_comp`).  The naive right twist `(φ p, φ q * u)` fails by an
  explicit commutator defect (`rightLiftCD_q_defect`).
* Chiral sector: `chiralCDAct g h (p,q) = (g*p*g*, h*q*g*)` descends to the
  left Peirce column (`leftCol_chiralBlockAct`); the Krein `ℓ²` quadratic
  form is preserved iff `g` is unitary and `h` is `Ω`-Krein
  (`kreinEllSq_chiralCDAct_iff`).
* Aporia (falsification) ledger: commutator of `A` becomes associator of
  the doubling (`assocDiff_opEmbed_opEmbed_opGenE`), star-asymmetry becomes
  commutator (`commDiff_opEmbed_opGenE`), and one more doubling turns the
  associator defect into a left-alternativity defect
  (`aporiaLeftAlt_tower`, `recursive_aporia_tower`).  Consequently no
  injective multiplicative embedding into an associative (resp.
  left-alternative) algebra exists once the defect is nonzero
  (`no_associative_embedding_of_noncomm`,
  `no_injective_mul_into_leftAlternative`).
* Commutative collapse: for commutative `C`, `cdToBlock Ω` is a genuine
  multiplicative embedding of the doubling into `Block2 C`; over a general
  ring its `00`/`01` defects are exact commutators
  (`cdToBlock_mul_defect_00`, `cdToBlock_mul_defect_01`).

Everything is proved over arbitrary rings/star rings with no centrality
or commutativity assumptions on `Ω` or the twisting units, except where
a hypothesis is stated explicitly.  No `sorry`/`admit`/`native_decide`.
-/

namespace InfoGeometry.Canonical.EpistemicPoset

open InfoGeometry.Canonical.AlbertCayleyDickson

variable {F : Type*} [CommRing F] {A : Type*} [Ring A] [Algebra F A] [StarRing A]

/-! ## The associative Peirce block carrier `Block2 A` -/

/-- The $2\times2$ Peirce block carrier over `A`: `[[a, b], [c, d]]`. -/
@[ext]
structure Block2 (A : Type*) where
  a : A
  b : A
  c : A
  d : A

instance [Inhabited A] : Inhabited (Block2 A) := ⟨⟨default, default, default, default⟩⟩

@[simp] theorem Block2.mk_a {A : Type*} (a b c d : A) : (⟨a, b, c, d⟩ : Block2 A).a = a := rfl
@[simp] theorem Block2.mk_b {A : Type*} (a b c d : A) : (⟨a, b, c, d⟩ : Block2 A).b = b := rfl
@[simp] theorem Block2.mk_c {A : Type*} (a b c d : A) : (⟨a, b, c, d⟩ : Block2 A).c = c := rfl
@[simp] theorem Block2.mk_d {A : Type*} (a b c d : A) : (⟨a, b, c, d⟩ : Block2 A).d = d := rfl

namespace Block2

instance : Zero (Block2 A) := ⟨⟨0, 0, 0, 0⟩⟩
instance : One (Block2 A) := ⟨⟨1, 0, 0, 1⟩⟩
instance : Add (Block2 A) := ⟨fun M N => ⟨M.a + N.a, M.b + N.b, M.c + N.c, M.d + N.d⟩⟩
instance : Sub (Block2 A) := ⟨fun M N => ⟨M.a - N.a, M.b - N.b, M.c - N.c, M.d - N.d⟩⟩
instance : Neg (Block2 A) := ⟨fun M => ⟨-M.a, -M.b, -M.c, -M.d⟩⟩

/-- Block matrix multiplication. -/
def blockMul (M N : Block2 A) : Block2 A :=
  ⟨M.a * N.a + M.b * N.c, M.a * N.b + M.b * N.d,
   M.c * N.a + M.d * N.c, M.c * N.b + M.d * N.d⟩

instance : Mul (Block2 A) := ⟨blockMul⟩

@[simp] theorem zero_a : (0 : Block2 A).a = 0 := rfl
@[simp] theorem zero_b : (0 : Block2 A).b = 0 := rfl
@[simp] theorem zero_c : (0 : Block2 A).c = 0 := rfl
@[simp] theorem zero_d : (0 : Block2 A).d = 0 := rfl
@[simp] theorem one_a : (1 : Block2 A).a = 1 := rfl
@[simp] theorem one_b : (1 : Block2 A).b = 0 := rfl
@[simp] theorem one_c : (1 : Block2 A).c = 0 := rfl
@[simp] theorem one_d : (1 : Block2 A).d = 1 := rfl
@[simp] theorem add_a (M N : Block2 A) : (M + N).a = M.a + N.a := rfl
@[simp] theorem add_b (M N : Block2 A) : (M + N).b = M.b + N.b := rfl
@[simp] theorem add_c (M N : Block2 A) : (M + N).c = M.c + N.c := rfl
@[simp] theorem add_d (M N : Block2 A) : (M + N).d = M.d + N.d := rfl
@[simp] theorem sub_a (M N : Block2 A) : (M - N).a = M.a - N.a := rfl
@[simp] theorem sub_b (M N : Block2 A) : (M - N).b = M.b - N.b := rfl
@[simp] theorem sub_c (M N : Block2 A) : (M - N).c = M.c - N.c := rfl
@[simp] theorem sub_d (M N : Block2 A) : (M - N).d = M.d - N.d := rfl
@[simp] theorem neg_a (M : Block2 A) : (-M).a = -M.a := rfl
@[simp] theorem neg_b (M : Block2 A) : (-M).b = -M.b := rfl
@[simp] theorem neg_c (M : Block2 A) : (-M).c = -M.c := rfl
@[simp] theorem neg_d (M : Block2 A) : (-M).d = -M.d := rfl
@[simp] theorem mul_a (M N : Block2 A) : (M * N).a = M.a * N.a + M.b * N.c := rfl
@[simp] theorem mul_b (M N : Block2 A) : (M * N).b = M.a * N.b + M.b * N.d := rfl
@[simp] theorem mul_c (M N : Block2 A) : (M * N).c = M.c * N.a + M.d * N.c := rfl
@[simp] theorem mul_d (M N : Block2 A) : (M * N).d = M.c * N.b + M.d * N.d := rfl

theorem blockMul_assoc (M N P : Block2 A) : (M * N) * P = M * (N * P) := by
  ext <;> simp only [mul_a, mul_b, mul_c, mul_d] <;> noncomm_ring

theorem blockMul_one_left (M : Block2 A) : (1 : Block2 A) * M = M := by
  ext <;> simp

theorem blockMul_one_right (M : Block2 A) : M * (1 : Block2 A) = M := by
  ext <;> simp

/-- Even (diagonal) Peirce part. -/
def projEven (M : Block2 A) : Block2 A := ⟨M.a, 0, 0, M.d⟩

/-- Odd (off-diagonal, lateral) Peirce part. -/
def projOdd (M : Block2 A) : Block2 A := ⟨0, M.b, M.c, 0⟩

theorem projEven_add_projOdd (M : Block2 A) :
    projEven M + projOdd M = M := by
  ext <;> simp [projEven, projOdd]

/-- The `Z₂` grading involution: odd part negated. -/
def gradeEps (M : Block2 A) : Block2 A := ⟨M.a, -M.b, -M.c, M.d⟩

theorem gradeEps_projEven (M : Block2 A) : gradeEps (projEven M) = projEven M := by
  ext <;> simp [gradeEps, projEven]

theorem gradeEps_projOdd (M : Block2 A) : gradeEps (projOdd M) = -projOdd M := by
  ext <;> simp [gradeEps, projOdd]

theorem gradeEps_gradeEps (M : Block2 A) : gradeEps (gradeEps M) = M := by
  ext <;> simp [gradeEps]

theorem gradeEps_mul (M N : Block2 A) :
    gradeEps (M * N) = gradeEps M * gradeEps N := by
  ext <;> simp [gradeEps] <;> abel

/-- Sheet interchange `[[a,b],[c,d]] ↦ [[d,c],[b,a]]`. -/
def sheetSwap (M : Block2 A) : Block2 A := ⟨M.d, M.c, M.b, M.a⟩

theorem sheetSwap_sheetSwap (M : Block2 A) : sheetSwap (sheetSwap M) = M := by
  ext <;> simp [sheetSwap]

/-- The bivector `K = [[0,1],[-1,0]]`, with `K² = -1`. -/
def bivectorK : Block2 A := ⟨0, 1, -1, 0⟩

theorem bivectorK_mul_self : bivectorK * bivectorK = (-1 : Block2 A) := by
  ext <;> simp [bivectorK, blockMul]

/-- The nilpotent lateral shift `[[0,0],[1,0]]`. -/
def lateralShift : Block2 A := ⟨0, 0, 1, 0⟩

theorem lateralShift_mul_self : (lateralShift : Block2 A) * lateralShift = 0 := by
  ext <;> simp [lateralShift, blockMul]

/-- Diagonal (chiral) block `diag(g, h)`. -/
def chiralDiag (g h : A) : Block2 A := ⟨g, 0, 0, h⟩

theorem chiralDiag_mul (g h g' h' : A) :
    chiralDiag g h * chiralDiag g' h' = chiralDiag (g * g') (h * h') := by
  ext <;> simp [chiralDiag, blockMul]

/-- Conjugate-transpose (block star) `[[a,b],[c,d]] ↦ [[a*,c*],[b*,d*]]`. -/
def blockStar (M : Block2 A) : Block2 A := ⟨star M.a, star M.c, star M.b, star M.d⟩

theorem blockStar_blockStar (M : Block2 A) : blockStar (blockStar M) = M := by
  ext <;> simp [blockStar]

theorem blockStar_blockMul (M N : Block2 A) :
    blockStar (M * N) = blockStar N * blockStar M := by
  ext <;> simp only [blockStar, mul_a, mul_b, mul_c, mul_d, star_add, star_mul] <;> noncomm_ring

/-- Koszul-signed `Z₂`-graded star: conjugate transpose composed with grading. -/
def koszulStar (M : Block2 A) : Block2 A := gradeEps (blockStar M)

theorem koszulStar_apply (M : Block2 A) :
    koszulStar M = ⟨star M.a, -star M.c, -star M.b, star M.d⟩ := rfl

end Block2

open Block2

/-! ## Krein adjoint `kreinAdj u = K_u⁻¹ (·)† K_u` -/

/-- The Krein metric block `K_u = diag(1, u)`. -/
def kreinK (u : Aˣ) : Block2 A := ⟨1, 0, 0, (u : A)⟩

/-- The inverse Krein block `K_u⁻¹ = diag(1, u⁻¹)`. -/
def kreinKInv (u : Aˣ) : Block2 A := ⟨1, 0, 0, ((u⁻¹ : Aˣ) : A)⟩

theorem kreinK_mul_kreinKInv (u : Aˣ) : kreinK u * kreinKInv u = 1 := by
  ext <;> simp [kreinK, kreinKInv, blockMul, ← Units.val_mul]

theorem kreinKInv_mul_kreinK (u : Aˣ) : kreinKInv u * kreinK u = 1 := by
  ext <;> simp [kreinK, kreinKInv, blockMul, ← Units.val_mul]

/-- Krein adjoint with respect to the self-adjoint unit `u`. -/
def kreinAdj (u : Aˣ) (M : Block2 A) : Block2 A :=
  kreinKInv u * blockStar M * kreinK u

theorem kreinAdj_components (u : Aˣ) (M : Block2 A) :
    kreinAdj u M =
      ⟨star M.a, star M.c * (u : A), ((u⁻¹ : Aˣ) : A) * star M.b,
       ((u⁻¹ : Aˣ) : A) * star M.d * (u : A)⟩ := by
  ext <;> simp [kreinAdj, kreinK, kreinKInv, blockStar, blockMul]

theorem star_coe_inv_of_star_coe_eq (u : Aˣ) (hu : star (u : A) = (u : A)) :
    star (((u⁻¹ : Aˣ) : A)) = ((u⁻¹ : Aˣ) : A) := by
  have hsu : star u = u := by
    apply Units.ext
    simp [hu]
  have h1 : star (u⁻¹) = u⁻¹ := by rw [star_inv, hsu]
  calc star (((u⁻¹ : Aˣ) : A)) = ((star (u⁻¹) : Aˣ) : A) := by simp
    _ = ((u⁻¹ : Aˣ) : A) := by rw [h1]

theorem blockStar_kreinK (u : Aˣ) (hu : star (u : A) = (u : A)) :
    blockStar (kreinK u) = kreinK u := by
  ext <;> simp [blockStar, kreinK, hu]

theorem blockStar_kreinKInv (u : Aˣ) (hu : star (u : A) = (u : A)) :
    blockStar (kreinKInv u) = kreinKInv u := by
  ext <;> simp [blockStar, kreinKInv, star_coe_inv_of_star_coe_eq u hu]

theorem kreinAdj_kreinAdj (u : Aˣ) (hu : star (u : A) = (u : A)) (M : Block2 A) :
    kreinAdj u (kreinAdj u M) = M := by
  simp only [kreinAdj, blockStar_blockMul, blockStar_kreinK u hu,
    blockStar_kreinKInv u hu, blockStar_blockStar, blockMul_assoc,
    kreinKInv_mul_kreinK, blockMul_one_right, blockMul_one_left]
  rw [← blockMul_assoc, kreinKInv_mul_kreinK, blockMul_one_left]

theorem kreinAdj_mul (u : Aˣ) (M N : Block2 A) :
    kreinAdj u (M * N) = kreinAdj u N * kreinAdj u M := by
  have h1 : kreinK u * kreinKInv u = 1 := kreinK_mul_kreinKInv u
  calc kreinAdj u (M * N)
      = kreinKInv u * blockStar N * (kreinK u * kreinKInv u) * blockStar M * kreinK u := by
        simp only [kreinAdj, blockStar_blockMul, h1, blockMul_one_right, blockMul_assoc]
    _ = kreinAdj u N * kreinAdj u M := by
        simp only [kreinAdj, blockMul_assoc]

/-- At `u = -1` the Krein adjoint is exactly the Koszul-signed star. -/
theorem kreinAdj_neg_one_eq_koszulStar (u : Aˣ) (hu1 : (u : A) = -1) (M : Block2 A) :
    kreinAdj u M = koszulStar M := by
  have huinv : ((u⁻¹ : Aˣ) : A) = -1 := by
    have hu : u = -1 := Units.ext (by simp [hu1])
    subst hu
    simp
  ext <;> simp [kreinAdj_components, koszulStar, gradeEps, blockStar, hu1, huinv]

/-! ## Chiral block action and Krein transport -/

/-- Left-column-compatible chiral action on blocks:
  `[[a,b],[c,d]] ↦ [[g*a*g*, g*b*g*], [h*c*g*, h*d*g*]]`. -/
def chiralBlockAct (g h : A) (M : Block2 A) : Block2 A :=
  ⟨g * M.a * star g, g * M.b * star g, h * M.c * star g, h * M.d * star g⟩

/-- `kreinAdj` commutes with the chiral block action under the three
  component conditions `hB`, `hC`, `hD` (which are also necessary). -/
theorem chiralBlockAct_kreinAdj_of (u : Aˣ) (g h : A)
    (hB : ∀ x : A, g * star x * star h * (u : A) = g * star x * (u : A) * star g)
    (hC : ∀ x : A, ((u⁻¹ : Aˣ) : A) * g * star x * star g =
      h * (((u⁻¹ : Aˣ) : A) * star x) * star g)
    (hD : ∀ x : A, ((u⁻¹ : Aˣ) : A) * g * star x * star h * (u : A) =
      h * (((u⁻¹ : Aˣ) : A) * star x * (u : A)) * star g)
    (M : Block2 A) :
    kreinAdj u (chiralBlockAct g h M) = chiralBlockAct g h (kreinAdj u M) := by
  ext
  · simp [kreinAdj_components, chiralBlockAct, star_mul, mul_assoc]
  · simp only [kreinAdj_components, chiralBlockAct, star_mul, star_star]
    simpa only [mul_assoc] using hB M.c
  · simp only [kreinAdj_components, chiralBlockAct, star_mul, star_star]
    simpa only [mul_assoc] using hC M.b
  · simp only [kreinAdj_components, chiralBlockAct, star_mul, star_star]
    simpa only [mul_assoc] using hD M.d

theorem chiralBlockAct_kreinAdj_iff (u : Aˣ) (g h : A) :
    (∀ M : Block2 A,
      kreinAdj u (chiralBlockAct g h M) = chiralBlockAct g h (kreinAdj u M)) ↔
    (∀ x : A, g * star x * star h * (u : A) = g * star x * (u : A) * star g) ∧
    (∀ x : A, ((u⁻¹ : Aˣ) : A) * g * star x * star g =
      h * (((u⁻¹ : Aˣ) : A) * star x) * star g) ∧
    (∀ x : A, ((u⁻¹ : Aˣ) : A) * g * star x * star h * (u : A) =
      h * (((u⁻¹ : Aˣ) : A) * star x * (u : A)) * star g) := by
  constructor
  · intro ht
    refine ⟨?_, ?_, ?_⟩
    · intro x
      have hx := congrArg Block2.b (ht ⟨0, 0, x, 0⟩)
      simpa [kreinAdj_components, chiralBlockAct, star_mul, mul_assoc] using hx
    · intro x
      have hx := congrArg Block2.c (ht ⟨0, x, 0, 0⟩)
      simpa [kreinAdj_components, chiralBlockAct, star_mul, mul_assoc] using hx
    · intro x
      have hx := congrArg Block2.d (ht ⟨0, 0, 0, x⟩)
      simpa [kreinAdj_components, chiralBlockAct, star_mul, mul_assoc] using hx
  · rintro ⟨hB, hC, hD⟩ M
    exact chiralBlockAct_kreinAdj_of u g h hB hC hD M

/-! ## Generic defect predicates and embedding obstructions -/

section Generic

variable {α β : Type*} [Sub α] [Zero α] [AddGroup β]

/-- Associator defect of a binary operation. -/
def assocDiff (μ : α → α → α) (x y z : α) : α := μ (μ x y) z - μ x (μ y z)

/-- Commutator defect of a binary operation. -/
def commDiff (μ : α → α → α) (x y : α) : α := μ x y - μ y x

/-- Left-alternativity defect of a binary operation. -/
def leftAltDiff (μ : α → α → α) (x y : α) : α := μ (μ x x) y - μ x (μ x y)

/-- Noncommutativity defect present. -/
def HasCommDefect (μ : α → α → α) : Prop := ∃ x y : α, μ x y ≠ μ y x

/-- Nonassociativity defect present. -/
def HasAssocDefect (μ : α → α → α) : Prop := ∃ x y z : α, assocDiff μ x y z ≠ 0

/-- Non-left-alternativity defect present. -/
def HasLeftAltDefect (μ : α → α → α) : Prop := ∃ x y : α, leftAltDiff μ x y ≠ 0

theorem assocDiff_eq_zero_of_injective_map {μ : α → α → α} {ν : β → β → β}
    {f : α → β} (hinj : Function.Injective f)
    (hmul : ∀ x y : α, f (μ x y) = ν (f x) (f y))
    (hsub : ∀ a b : α, f (a - b) = f a - f b) (h00 : (0 : α) - 0 = 0)
    (hν : ∀ a b c : β, assocDiff ν a b c = 0) (x y z : α) :
    assocDiff μ x y z = 0 := by
  have hf0 : f 0 = 0 := by
    have h0 := hsub 0 0
    rw [h00] at h0
    simpa using h0
  apply hinj
  rw [hf0]
  simp only [assocDiff, hsub, hmul]
  exact hν (f x) (f y) (f z)

theorem leftAltDiff_eq_zero_of_injective_map {μ : α → α → α} {ν : β → β → β}
    {f : α → β} (hinj : Function.Injective f)
    (hmul : ∀ x y : α, f (μ x y) = ν (f x) (f y))
    (hsub : ∀ a b : α, f (a - b) = f a - f b) (h00 : (0 : α) - 0 = 0)
    (hν : ∀ a b : β, leftAltDiff ν a b = 0) (x y : α) :
    leftAltDiff μ x y = 0 := by
  have hf0 : f 0 = 0 := by
    have h0 := hsub 0 0
    rw [h00] at h0
    simpa using h0
  apply hinj
  rw [hf0]
  simp only [leftAltDiff, hsub, hmul]
  exact hν (f x) (f y)

/-- No injective multiplicative embedding of a nonassociative operation
  into an associative one. -/
theorem no_injective_mul_into_associative {μ : α → α → α} {ν : β → β → β}
    (h00 : (0 : α) - 0 = 0)
    (hdef : HasAssocDefect μ)
    (hν : ∀ a b c : β, assocDiff ν a b c = 0) :
    ¬ ∃ f : α → β, Function.Injective f ∧
      (∀ x y : α, f (μ x y) = ν (f x) (f y)) ∧
      (∀ a b : α, f (a - b) = f a - f b) := by
  rintro ⟨f, hinj, hmul, hsub⟩
  obtain ⟨x, y, z, hz⟩ := hdef
  exact hz (assocDiff_eq_zero_of_injective_map hinj hmul hsub h00 hν x y z)

/-- No injective multiplicative embedding of a non-left-alternative
  operation into a left-alternative one. -/
theorem no_injective_mul_into_leftAlternative {μ : α → α → α} {ν : β → β → β}
    (h00 : (0 : α) - 0 = 0)
    (hdef : HasLeftAltDefect μ)
    (hν : ∀ a b : β, leftAltDiff ν a b = 0) :
    ¬ ∃ f : α → β, Function.Injective f ∧
      (∀ x y : α, f (μ x y) = ν (f x) (f y)) ∧
      (∀ a b : α, f (a - b) = f a - f b) := by
  rintro ⟨f, hinj, hmul, hsub⟩
  obtain ⟨x, y, hz⟩ := hdef
  exact hz (leftAltDiff_eq_zero_of_injective_map hinj hmul hsub h00 hν x y)

/-- Generic Cayley--Dickson doubling of a binary operation with involution:
  `(a,b) ⋆ (c,d) = (a·c + (d*·Ω)·b, d·a + b·c*)`. -/
def cdGenMul [Add α] (μ : α → α → α) (σ : α → α) (Ω : α) (z w : α × α) : α × α :=
  (μ z.1 w.1 + μ (μ (σ w.2) Ω) z.2, μ w.2 z.1 + μ z.2 (σ w.1))

end Generic

/-! ## Operator-twisted Cayley--Dickson carrier (owner: `AlbertStep.mulKrein`) -/

variable {γ : F}

/-- Particle-channel embedding `ι(p) = (p, 0)`. -/
def opEmbed (p : A) : AlbertStep F A γ := ⟨p, 0⟩

/-- Doubling generator `E = (0, 1)`. -/
def opGenE : AlbertStep F A γ := ⟨0, 1⟩

theorem mulKrein_opEmbed (Ω : A) (p r : A) :
    AlbertStep.mulKrein Ω (opEmbed p : AlbertStep F A γ) (opEmbed r) = opEmbed (p * r) := by
  ext <;> simp [AlbertStep.mulKrein, opEmbed]

theorem mulKrein_opEmbed_opGenE (Ω : A) (p : A) :
    AlbertStep.mulKrein Ω (opEmbed p) (opGenE : AlbertStep F A γ) = ⟨0, p⟩ := by
  ext <;> simp [AlbertStep.mulKrein, opEmbed, opGenE]

theorem mulKrein_opGenE_opEmbed (Ω : A) (p : A) :
    AlbertStep.mulKrein Ω (opGenE : AlbertStep F A γ) (opEmbed p) = ⟨0, star p⟩ := by
  ext <;> simp [AlbertStep.mulKrein, opEmbed, opGenE]

/-- Star-asymmetry of `A` becomes the commutator defect of the doubling:
  `[ι(p), E] = (0, p - p*)`. -/
theorem commDiff_opEmbed_opGenE (Ω : A) (p : A) :
    commDiff (AlbertStep.mulKrein Ω) (opEmbed p) (opGenE : AlbertStep F A γ) =
      ⟨0, p - star p⟩ := by
  ext <;> simp [commDiff, AlbertStep.mulKrein, opEmbed, opGenE] <;> noncomm_ring

/-- Commutator of `A` becomes associator of the doubling:
  `assoc(ι(p), ι(r), E) = (0, p*r - r*p)`. -/
theorem assocDiff_opEmbed_opEmbed_opGenE (Ω : A) (p r : A) :
    assocDiff (AlbertStep.mulKrein Ω) (opEmbed p) (opEmbed r)
        (opGenE : AlbertStep F A γ) = ⟨0, p * r - r * p⟩ := by
  ext <;> simp [assocDiff, AlbertStep.mulKrein, opEmbed, opGenE] <;> noncomm_ring

/-- No injective multiplicative embedding of the operator-twisted doubling
  into any associative ring once `A` is noncommutative. -/
theorem no_associative_embedding_of_noncomm (Ω : A)
    (hex : ∃ p r : A, p * r ≠ r * p) :
    ∀ {B : Type*} [Ring B] (f : AlbertStep F A γ → B),
      Function.Injective f →
      (∀ z w, f (AlbertStep.mulKrein Ω z w) = f z * f w) →
      (∀ a b, f (a - b) = f a - f b) → False := by
  obtain ⟨p, r, hpr⟩ := hex
  intro B _ f hinj hmul hsub
  have hdef : HasAssocDefect (α := AlbertStep F A γ) (AlbertStep.mulKrein Ω) := by
    refine ⟨opEmbed p, opEmbed r, opGenE, ?_⟩
    rw [assocDiff_opEmbed_opEmbed_opGenE]
    intro hzero
    have hq := congrArg AlbertStep.q hzero
    simp only [AlbertStep.sub_q, AlbertStep.zero_q] at hq
    exact hpr (sub_eq_zero.mp hq)
  exact no_injective_mul_into_associative (μ := AlbertStep.mulKrein Ω) (ν := fun a b : B => a * b)
    (by ext <;> simp) hdef (fun a b c => by simp [assocDiff, mul_assoc]) ⟨f, hinj, hmul, hsub⟩

/-! ## Congruence-cocycle lifts -/

variable {B : Type*} [Ring B] [Algebra F B] [StarRing B]

/-- Left Krein-congruence lift `(p,q) ↦ (φ p, u * φ q)`. -/
def liftCD (φ : A ≃⋆ₐ[F] B) (u : B) (z : AlbertStep F A γ) : AlbertStep F B γ :=
  ⟨φ z.p, u * φ z.q⟩

/-- The congruence lift preserves `mulKrein` under Krein congruence
  `u* * ΩB * u = φ ΩA`. -/
theorem liftCD_mulKrein (φ : A ≃⋆ₐ[F] B) (u : B) (ΩA : A) (ΩB : B)
    (hcong : star u * ΩB * u = φ ΩA) (z w : AlbertStep F A γ) :
    liftCD φ u (AlbertStep.mulKrein ΩA z w) =
      AlbertStep.mulKrein ΩB (liftCD φ u z) (liftCD φ u w) := by
  ext <;> simp [liftCD, AlbertStep.mulKrein, map_add, map_mul, map_star, ← hcong, star_mul, mul_assoc, mul_add]

/-- Krein congruences compose: the cocycle condition is multiplicative. -/
theorem liftCD_cong_comp {C : Type*} [Ring C] [Algebra F C] [StarRing C]
    (φ : A ≃⋆ₐ[F] B) (ψ : B ≃⋆ₐ[F] C) (u : B) (v : C)
    (ΩA : A) (ΩB : B) (ΩC : C)
    (h1 : star u * ΩB * u = φ ΩA) (h2 : star v * ΩC * v = ψ ΩB) :
    star (v * ψ u) * ΩC * (v * ψ u) = (φ.trans ψ) ΩA := by
  calc star (v * ψ u) * ΩC * (v * ψ u)
      = star (ψ u) * (star v * ΩC * v) * ψ u := by
        simp only [star_mul, map_mul, map_star]; noncomm_ring
    _ = star (ψ u) * ψ ΩB * ψ u := by rw [h2]
    _ = ψ (star u * ΩB * u) := by simp only [← map_star, map_mul]
    _ = ψ (φ ΩA) := by rw [h1]
    _ = (φ.trans ψ) ΩA := (StarAlgEquiv.trans_apply φ ψ ΩA).symm

/-- Composition of congruence lifts is a congruence lift (1-cocycle law). -/
theorem liftCD_comp {C : Type*} [Ring C] [Algebra F C] [StarRing C]
    (φ : A ≃⋆ₐ[F] B) (ψ : B ≃⋆ₐ[F] C) (u : B) (v : C) (z : AlbertStep F A γ) :
    liftCD ψ v (liftCD φ u z) = liftCD (φ.trans ψ) (v * ψ u) z := by
  ext <;> simp [liftCD, mul_assoc]

/-- The congruence lift as an equivalence, for a unit twist `u`. -/
def liftCDEquiv (φ : A ≃⋆ₐ[F] B) (u : Bˣ) (ΩA : A) (ΩB : B)
    (hcong : star (u : B) * ΩB * (u : B) = φ ΩA) :
    AlbertStep F A γ ≃ AlbertStep F B γ where
  toFun := liftCD φ (u : B)
  invFun := liftCD φ.symm (φ.symm (((u⁻¹ : Bˣ) : B)))
  left_inv z := by
    ext <;> simp [liftCD, ← map_mul, ← Units.val_mul]
  right_inv z := by
    ext <;> simp [liftCD, ← map_mul, ← Units.val_mul]

theorem liftCDEquiv_mulKrein (φ : A ≃⋆ₐ[F] B) (u : Bˣ) (ΩA : A) (ΩB : B)
    (hcong : star (u : B) * ΩB * (u : B) = φ ΩA) (z w : AlbertStep F A γ) :
    liftCDEquiv φ u ΩA ΩB hcong (AlbertStep.mulKrein ΩA z w) =
      AlbertStep.mulKrein ΩB (liftCDEquiv φ u ΩA ΩB hcong z)
        (liftCDEquiv φ u ΩA ΩB hcong w) :=
  liftCD_mulKrein φ (u : B) ΩA ΩB hcong z w

/-! ## The naive right twist and its commutator defect -/

/-- Naive right twist `(p,q) ↦ (φ p, φ q * u)`. -/
def rightLiftCD (φ : A ≃⋆ₐ[F] B) (u : B) (z : AlbertStep F A γ) : AlbertStep F B γ :=
  ⟨φ z.p, φ z.q * u⟩

/-- Exact lateral defect of the naive right twist: the obstruction is the
  commutator of `u` with the particle components. -/
theorem rightLiftCD_q_defect (φ : A ≃⋆ₐ[F] B) (u : B) (ΩA : A) (ΩB : B)
    (z w : AlbertStep F A γ) :
    (rightLiftCD φ u (AlbertStep.mulKrein ΩA z w)).q =
      (AlbertStep.mulKrein ΩB (rightLiftCD φ u z) (rightLiftCD φ u w)).q +
        (φ w.q * (φ z.p * u - u * φ z.p) +
          φ z.q * (φ (star w.p) * u - u * φ (star w.p))) := by
  simp only [rightLiftCD, AlbertStep.mulKrein_q, map_add, map_mul, map_star]
  noncomm_ring

/-! ## Block representation `cdToBlock` and commutative collapse -/

/-- Adjugate block representation `[[p, q], [Ω * q*, p*]]`. -/
def cdToBlock (Ω : A) (z : AlbertStep F A γ) : Block2 A :=
  ⟨z.p, z.q, Ω * star z.q, star z.p⟩

theorem cdToBlock_injective (Ω : A) : Function.Injective (cdToBlock (F := F) (γ := γ) Ω) := by
  intro z w h
  have ha := congrArg Block2.a h
  have hb := congrArg Block2.b h
  simp only [cdToBlock] at ha hb
  exact AlbertStep.ext ha hb

/-- Exact `00`-defect of `cdToBlock` over a general ring. -/
theorem cdToBlock_mul_defect_00 (Ω : A) (z w : AlbertStep F A γ) :
    (cdToBlock Ω z * cdToBlock Ω w).a - (cdToBlock Ω (AlbertStep.mulKrein Ω z w)).a =
      z.q * (Ω * star w.q) - star w.q * Ω * z.q := by
  simp only [cdToBlock, Block2.mul_a, Block2.mk_a, Block2.mk_b, Block2.mk_c, AlbertStep.mulKrein_p]
  noncomm_ring

/-- Exact `01`-defect of `cdToBlock` over a general ring:
  the obstruction is the commutator `[z.p, w.q]`. -/
theorem cdToBlock_mul_defect_01 (Ω : A) (z w : AlbertStep F A γ) :
    (cdToBlock Ω z * cdToBlock Ω w).b - (cdToBlock Ω (AlbertStep.mulKrein Ω z w)).b =
      z.p * w.q - w.q * z.p := by
  simp only [cdToBlock, Block2.mul_b, Block2.mk_a, Block2.mk_b, Block2.mk_d, AlbertStep.mulKrein_q]
  noncomm_ring

section Commutative

variable {C : Type*} [CommRing C] [StarRing C] [Algebra F C]

/-- Commutative collapse: for commutative `C` and self-adjoint `Ω`,
  `cdToBlock` is multiplicative into `Block2 C`. -/
theorem cdToBlock_mul_comm (Ω : C) (hΩ : star Ω = Ω) (z w : AlbertStep F C γ) :
    cdToBlock Ω (AlbertStep.mulKrein Ω z w) = cdToBlock Ω z * cdToBlock Ω w := by
  ext <;> simp [cdToBlock, Block2.blockMul, AlbertStep.mulKrein, star_add, star_mul, hΩ] <;> ring

end Commutative

/-! ## Left Peirce column and chiral descent -/

/-- The left Peirce column `[[a,b],[c,d]] ↦ (a, c)`. -/
def leftCol (M : Block2 A) : AlbertStep F A γ := ⟨M.a, M.c⟩

/-- Chiral action on the doubling `(p,q) ↦ (g*p*g*, h*q*g*)`. -/
def chiralCDAct (g h : A) (z : AlbertStep F A γ) : AlbertStep F A γ :=
  ⟨g * z.p * star g, h * z.q * star g⟩

theorem leftCol_chiralBlockAct (g h : A) (M : Block2 A) :
    (leftCol (chiralBlockAct g h M) : AlbertStep F A γ) = chiralCDAct g h (leftCol M) := rfl

theorem chiralCDAct_conj (g h : A) (z : AlbertStep F A γ) :
    AlbertStep.conj (chiralCDAct g h z) = chiralCDAct g h (AlbertStep.conj z) := by
  ext <;> simp [chiralCDAct, AlbertStep.conj, star_mul, star_star, mul_neg, neg_mul] <;> noncomm_ring

/-- Diagonal chiral action `(g,g)` preserves `mulKrein Ω` when `g` is
  unitary (`g* * g = 1`) and `Ω`-Krein-unitary (`g* * Ω * g = Ω`). -/
theorem chiralCDAct_mulKrein_of_eq (g : A) (Ω : A)
    (hu : star g * g = 1) (hk : star g * Ω * g = Ω) (z w : AlbertStep F A γ) :
    chiralCDAct g g (AlbertStep.mulKrein Ω z w) =
      AlbertStep.mulKrein Ω (chiralCDAct g g z) (chiralCDAct g g w) := by
  ext
  · simp only [chiralCDAct, AlbertStep.mulKrein_p, star_mul, star_star]
    rw [mul_add, add_mul]
    congr 1
    · calc g * (z.p * w.p) * star g
          = g * z.p * (star g * g) * w.p * star g := by rw [hu]; noncomm_ring
        _ = g * z.p * star g * (g * w.p * star g) := by noncomm_ring
    · calc g * (star w.q * Ω * z.q) * star g
          = g * star w.q * (star g * Ω * g) * z.q * star g := by rw [hk]; noncomm_ring
        _ = g * (star w.q * star g) * Ω * (g * z.q * star g) := by noncomm_ring
  · simp only [chiralCDAct, AlbertStep.mulKrein_q, star_mul, star_star]
    rw [mul_add, add_mul]
    congr 1
    · calc g * (w.q * z.p) * star g
          = g * w.q * (star g * g) * z.p * star g := by rw [hu]; noncomm_ring
        _ = g * w.q * star g * (g * z.p * star g) := by noncomm_ring
    · calc g * (z.q * star w.p) * star g
          = g * z.q * (star g * g) * star w.p * star g := by rw [hu]; noncomm_ring
        _ = g * z.q * star g * (g * (star w.p * star g)) := by noncomm_ring

/-! ## Krein `ℓ²` form and sharp chiral filter -/

/-- Krein `ℓ²` quadratic form `p* * p + q* * Ω * q`. -/
def kreinEllSq (Ω : A) (z : AlbertStep F A γ) : A :=
  star z.p * z.p + star z.q * Ω * z.q

theorem kreinEllSq_chiralCDAct_of (g h : A) (Ω : A)
    (hu : star g * g = 1) (hk : star h * Ω * h = Ω) (z : AlbertStep F A γ) :
    kreinEllSq Ω (chiralCDAct g h z) = g * kreinEllSq Ω z * star g := by
  have e1 : star (g * z.p * star g) * (g * z.p * star g) =
      g * (star z.p * z.p) * star g := by
    calc star (g * z.p * star g) * (g * z.p * star g)
        = g * star z.p * (star g * g) * z.p * star g := by
          simp only [star_mul, star_star]; noncomm_ring
      _ = g * (star z.p * z.p) * star g := by rw [hu]; noncomm_ring
  have e2 : star (h * z.q * star g) * Ω * (h * z.q * star g) =
      g * (star z.q * Ω * z.q) * star g := by
    calc star (h * z.q * star g) * Ω * (h * z.q * star g)
        = g * star z.q * (star h * Ω * h) * z.q * star g := by
          simp only [star_mul, star_star]; noncomm_ring
      _ = g * (star z.q * Ω * z.q) * star g := by rw [hk]; noncomm_ring
  simp only [kreinEllSq, chiralCDAct]
  rw [e1, e2, mul_add, add_mul]

theorem kreinEllSq_chiralCDAct_embed (g h : A) (Ω : A) (p : A) :
    kreinEllSq Ω (chiralCDAct g h (opEmbed p : AlbertStep F A γ)) =
      g * star p * (star g * g) * p * star g := by
  simp only [kreinEllSq, chiralCDAct, opEmbed, star_mul, star_star, star_zero,
    mul_zero, zero_mul, add_zero]
  noncomm_ring

theorem kreinEllSq_chiralCDAct_genE (g h : A) (Ω : A) :
    kreinEllSq Ω (chiralCDAct g h (opGenE : AlbertStep F A γ)) =
      g * (star h * Ω * h) * star g := by
  simp only [kreinEllSq, chiralCDAct, opGenE, star_mul, star_star, star_one,
    star_zero, mul_one, one_mul, mul_zero, zero_mul, zero_add]
  noncomm_ring

/-- Sharp filter: the Krein `ℓ²` form is preserved by the chiral action
  for all `z` iff `g` is unitary and `h` is `Ω`-Krein-unitary. -/
theorem kreinEllSq_chiralCDAct_iff (g h : A) (Ω : A)
    (hg : IsUnit g) :
    (∀ z : AlbertStep F A γ,
      kreinEllSq Ω (chiralCDAct g h z) = g * kreinEllSq Ω z * star g) ↔
    star g * g = 1 ∧ star h * Ω * h = Ω := by
  obtain ⟨gu, rfl⟩ := hg
  constructor
  · intro ht
    constructor
    · have h1 := ht (opEmbed (1 : A))
      rw [kreinEllSq_chiralCDAct_embed] at h1
      simp only [kreinEllSq, opEmbed, star_one, mul_one, one_mul, mul_zero, zero_mul,
        add_zero, star_zero] at h1
      simp only [← mul_assoc] at h1
      rw [show star (gu : A) = ((star gu : Aˣ) : A) by simp] at h1 ⊢
      have h3 : ((star gu : Aˣ) : A) * (gu : A) * ((star gu : Aˣ) : A) =
          ((star gu : Aˣ) : A) :=
        (Units.isUnit gu).mul_left_cancel (by simpa [mul_assoc] using h1)
      have h3' : ((star gu : Aˣ) : A) * (gu : A) * ((star gu : Aˣ) : A) =
          1 * ((star gu : Aˣ) : A) := by simpa using h3
      exact (Units.isUnit (star gu)).mul_right_cancel h3'
    · have h1 := ht (opGenE : AlbertStep F A γ)
      rw [kreinEllSq_chiralCDAct_genE] at h1
      simp only [kreinEllSq, opGenE, star_one, mul_one, one_mul, mul_zero, zero_mul,
        add_zero, star_zero, zero_add] at h1
      simp only [← mul_assoc] at h1
      rw [show star (gu : A) = ((star gu : Aˣ) : A) by simp] at h1
      have h3 : star h * Ω * h * ((star gu : Aˣ) : A) = Ω * ((star gu : Aˣ) : A) :=
        (Units.isUnit gu).mul_left_cancel (by simpa [mul_assoc] using h1)
      exact (Units.isUnit (star gu)).mul_right_cancel h3
  · rintro ⟨hu, hk⟩ z
    exact kreinEllSq_chiralCDAct_of (gu : A) h (Ω) hu hk z

/-! ## Recursive aporia tower -/

/-- Level 4 of the tower: doubling the doubling converts the associator
  defect into a left-alternativity defect.  With `X = (0, ι(t))` and
  `Y = (ι(s), 0)` in `OpCD(OpCD(A))`, the left-alternator's first component
  is `ι((t* * t) * s - (s * t*) * t)`. -/
theorem aporiaLeftAlt_tower (Ω' : A) {γ' : F} (t s : A)
    (ht : star t * t * s ≠ (s * star t) * t) :
    leftAltDiff
      (cdGenMul (α := AlbertStep F A γ') (AlbertStep.mulKrein Ω') AlbertStep.conj 1)
      (0, opEmbed t) (opEmbed s, 0) ≠ 0 := by
  have hfst : (leftAltDiff
      (cdGenMul (α := AlbertStep F A γ') (AlbertStep.mulKrein Ω') AlbertStep.conj 1)
      (0, opEmbed t) (opEmbed s, 0)).1 =
        opEmbed (star t * t * s - (s * star t) * t) := by
    ext <;> simp [leftAltDiff, cdGenMul, AlbertStep.mulKrein, AlbertStep.conj,
      opEmbed] <;> noncomm_ring
  intro hzero
  have h1 := congrArg Prod.fst hzero
  rw [hfst] at h1
  have h2 := congrArg AlbertStep.p h1
  simp only [opEmbed, AlbertStep.zero_p] at h2
  exact ht (sub_eq_zero.mp h2)

/-- The recursive aporia tower: star-asymmetry → commutator defect →
  associator defect → left-alternativity defect, in one conjunction. -/
theorem recursive_aporia_tower (Ω : A) (p r t s : A)
    (hp : p ≠ star p) (hcomm : p * r ≠ r * p)
    (hleft : star t * t * s ≠ (s * star t) * t) :
    HasCommDefect (AlbertStep.mulKrein Ω : AlbertStep F A γ → AlbertStep F A γ → AlbertStep F A γ) ∧
    HasAssocDefect (AlbertStep.mulKrein Ω : AlbertStep F A γ → AlbertStep F A γ → AlbertStep F A γ) ∧
    HasLeftAltDefect
      (cdGenMul (α := AlbertStep F A γ) (AlbertStep.mulKrein Ω) AlbertStep.conj 1) := by
  refine ⟨⟨opEmbed p, opGenE, ?_⟩, ⟨opEmbed p, opEmbed r, opGenE, ?_⟩,
    ⟨(0, opEmbed t), (opEmbed s, 0), aporiaLeftAlt_tower (γ' := γ) Ω t s hleft⟩⟩
  · simp only [mulKrein_opEmbed_opGenE, mulKrein_opGenE_opEmbed]
    intro hEq
    have hq := congrArg AlbertStep.q hEq
    exact hp hq
  · rw [assocDiff_opEmbed_opEmbed_opGenE]
    intro hzero
    have hq := congrArg AlbertStep.q hzero
    simp only [AlbertStep.zero_q] at hq
    exact hcomm (sub_eq_zero.mp hq)

/-- Master synthesis: the falsification ledger and the surviving bridge,
  packaged as one conjunction over arbitrary `A`. -/
theorem master_chiral_krein_cayley_dickson_synthesis
    (Ω : A) (p r t s : A)
    (hp : p ≠ star p) (hcomm : p * r ≠ r * p)
    (hleft : star t * t * s ≠ (s * star t) * t)
    (g h : A) (hg : IsUnit g) :
    (∀ {B : Type*} [Ring B] (f : AlbertStep F A γ → B),
      Function.Injective f →
      (∀ z w, f (AlbertStep.mulKrein Ω z w) = f z * f w) →
      (∀ a b, f (a - b) = f a - f b) → False) ∧
    (∀ {B : Type*} [Ring B] (f : AlbertStep F A γ × AlbertStep F A γ → B),
      Function.Injective f →
      (∀ z w, f (cdGenMul (AlbertStep.mulKrein Ω) AlbertStep.conj 1 z w) = f z * f w) →
      (∀ a b, f (a - b) = f a - f b) →
      (∀ x y : B, (x * x) * y = x * (x * y)) → False) ∧
    ((∀ z : AlbertStep F A γ,
      kreinEllSq Ω (chiralCDAct g h z) = g * kreinEllSq Ω z * star g) ↔
      star g * g = 1 ∧ star h * Ω * h = Ω) ∧
    HasCommDefect (AlbertStep.mulKrein Ω : AlbertStep F A γ → AlbertStep F A γ → AlbertStep F A γ) ∧
    HasAssocDefect (AlbertStep.mulKrein Ω : AlbertStep F A γ → AlbertStep F A γ → AlbertStep F A γ) ∧
    HasLeftAltDefect
      (cdGenMul (α := AlbertStep F A γ) (AlbertStep.mulKrein Ω) AlbertStep.conj 1) := by
  obtain ⟨hC, hA, hL⟩ := recursive_aporia_tower (γ := γ) Ω p r t s hp hcomm hleft
  refine ⟨?_, ?_, kreinEllSq_chiralCDAct_iff g h Ω hg, hC, hA, hL⟩
  · exact no_associative_embedding_of_noncomm (γ := γ) Ω ⟨p, r, hcomm⟩
  · intro B _ f hinj hmul hsub hleftB
    exact no_injective_mul_into_leftAlternative
      (μ := cdGenMul (α := AlbertStep F A γ) (AlbertStep.mulKrein Ω) AlbertStep.conj 1)
      (ν := fun a b : B => a * b) (by ext <;> simp)
      ⟨(0, opEmbed t), (opEmbed s, 0), aporiaLeftAlt_tower (γ' := γ) Ω t s hleft⟩
      (fun a b => by simp [leftAltDiff, hleftB a b])
      ⟨f, hinj, hmul, hsub⟩

end InfoGeometry.Canonical.EpistemicPoset
