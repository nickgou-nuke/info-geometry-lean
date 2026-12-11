/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.Colimit.Module
import Mathlib.Tactic
import InfoGeometry.Algebra.FiniteSpinAlgebra
set_option autoImplicit false

/-
#### Algebraic direct limit of a sequential module tower
-/

section TensorTowerColimit

variable {B : Type*} [Ring B]
variable (A : ℕ → Type*)
variable [∀ n, AddCommGroup (A n)] [∀ n, Module B (A n)]
variable (iota : ∀ n, A n →ₗ[B] A (n + 1))
variable (A_inf : Type*) [AddCommGroup A_inf] [Module B A_inf]
variable (psi : ∀ n, A n →ₗ[B] A_inf)
variable (psi_comm : ∀ n, (psi (n + 1)).comp (iota n) = psi n)

/-! ## The algebraic direct limit of a sequential module tower -/

/-- The transition map from stage `n` to stage `m`, obtained by composing the
successor maps along the order interval. -/
def towerMap (n m : ℕ) (h : n ≤ m) : A n →ₗ[B] A m :=
  Nat.leRecOn h (@fun k f => (iota k).comp f) LinearMap.id

@[simp]
theorem towerMap_refl (n : ℕ) : towerMap (A := A) (iota := iota) n n le_rfl = LinearMap.id := by
  rw [towerMap, Nat.leRecOn_self]

theorem towerMap_succ (n m : ℕ) (h : n ≤ m) :
    towerMap (A := A) (iota := iota) n (m + 1) (Nat.le_trans h (Nat.le_succ m)) =
      (iota m).comp (towerMap (A := A) (iota := iota) n m h) := by
  unfold towerMap
  rw [Nat.leRecOn_trans h (Nat.le_succ m), Nat.leRecOn_succ']

theorem towerMap_comp (i j k : ℕ) (hij : i ≤ j) (hjk : j ≤ k) :
    (towerMap (A := A) (iota := iota) j k hjk).comp
      (towerMap (A := A) (iota := iota) i j hij) =
        towerMap (A := A) (iota := iota) i k (Nat.le_trans hij hjk) := by
  induction k, hjk using Nat.le_induction with
  | base => simp [towerMap_refl]
  | succ k hk ih =>
      rw [towerMap_succ (A := A) (iota := iota) j k hk,
        towerMap_succ (A := A) (iota := iota) i k (Nat.le_trans hij hk),
        LinearMap.comp_assoc, ih]

instance towerMap_directedSystem :
    DirectedSystem A (fun n m h => towerMap (A := A) (iota := iota) n m h) :=
  ⟨fun x => by simp [towerMap_refl],
   fun {k j i} hij hjk x => by
     simpa only [LinearMap.comp_apply] using
       congrArg (fun f => f x)
         (towerMap_comp (A := A) (iota := iota) i j k hij hjk)⟩

/-- The sequential module colimit, constructed by Mathlib's direct-limit
quotient. -/
@[reducible] def TowerLimit := Module.DirectLimit A
  (fun n m h => towerMap (A := A) (iota := iota) n m h)

/-- The canonical linear map from a finite stage into the algebraic direct
limit. -/
noncomputable def towerOf (n : ℕ) : A n →ₗ[B] TowerLimit (A := A) (iota := iota) :=
  Module.DirectLimit.of B ℕ A
    (fun n m h => towerMap (A := A) (iota := iota) n m h) n

/-- Iterated bonding maps are injective when each successor map is injective. -/
theorem towerMap_injective
    (h_iota : ∀ n, Function.Injective (iota n))
    (n m : ℕ) (h : n ≤ m) :
    Function.Injective (towerMap (A := A) (iota := iota) n m h) := by
  refine Nat.le_induction ?base ?succ m h
  · intro x y hxy
    simpa only [towerMap, Nat.leRecOn_self, LinearMap.id_apply] using hxy
  · intro k hk ih x y hxy
    exact ih (h_iota k (by
      rw [towerMap_succ (A := A) (iota := iota) n k hk] at hxy
      exact hxy))

/-- Every finite stage embeds into the algebraic direct limit when all bonding
maps are injective. -/
theorem towerOf_injective
    (h_iota : ∀ n, Function.Injective (iota n))
    (n : ℕ) : Function.Injective (towerOf (A := A) (iota := iota) n) := by
  intro x y hxy
  obtain ⟨m, hm, hmap⟩ :=
    Module.DirectLimit.exists_eq_of_of_eq (R := B) (ι := ℕ)
      (G := A) (f := fun n m h => towerMap (A := A) (iota := iota) n m h) hxy
  exact towerMap_injective (A := A) (iota := iota) h_iota n m hm hmap

/-- A zero stage image in the direct limit is zero at some later finite stage. -/
theorem towerOf_zero_exact (n : ℕ) (x : A n)
    (hx : towerOf (A := A) (iota := iota) n x = 0) :
    ∃ m, ∃ hm : n ≤ m, towerMap (A := A) (iota := iota) n m hm x = 0 := by
  exact Module.DirectLimit.of.zero_exact hx

/-- The unique linear map out of the sequential direct limit induced by a
compatible family of linear maps from its stages. -/
noncomputable def towerLift {P : Type*} [AddCommMonoid P] [Module B P]
    (g : ∀ n, A n →ₗ[B] P)
    (hg : ∀ n m (h : n ≤ m) x,
      g m (towerMap (A := A) (iota := iota) n m h x) = g n x) :
    TowerLimit (A := A) (iota := iota) →ₗ[B] P :=
  Module.DirectLimit.lift B ℕ A
    (fun n m h => towerMap (A := A) (iota := iota) n m h) g hg

@[simp]
theorem towerLift_towerOf {P : Type*} [AddCommMonoid P] [Module B P]
    (g : ∀ n, A n →ₗ[B] P)
    (hg : ∀ n m (h : n ≤ m) x,
      g m (towerMap (A := A) (iota := iota) n m h x) = g n x)
    (n : ℕ) (x : A n) :
    towerLift (A := A) (iota := iota) g hg (towerOf (A := A) (iota := iota) n x) = g n x := by
  simp [towerLift, towerOf]

theorem towerLift_unique {P : Type*} [AddCommMonoid P] [Module B P]
    (g : ∀ n, A n →ₗ[B] P)
    (hg : ∀ n m (h : n ≤ m) x,
      g m (towerMap (A := A) (iota := iota) n m h x) = g n x)
    (F : TowerLimit (A := A) (iota := iota) →ₗ[B] P)
    (hF : ∀ n x, F (towerOf (A := A) (iota := iota) n x) = g n x) :
    F = towerLift (A := A) (iota := iota) g hg := by
  apply Module.DirectLimit.hom_ext
  intro n
  ext x
  calc
    F (towerOf (A := A) (iota := iota) n x) = g n x := hF n x
    _ = towerLift (A := A) (iota := iota) g hg
        (towerOf (A := A) (iota := iota) n x) := by simp

include psi_comm

def iota_seq (n : ℕ) : ∀ m, A n →ₗ[B] A (n + m) :=
  Nat.rec (motive := fun m => A n →ₗ[B] A (n + m))
    LinearMap.id (fun m f => (iota (n + m)).comp f)

theorem psi_comp_iota_seq (n m : ℕ) :
    (psi (n + m)).comp (iota_seq A iota n m) = psi n := by
  induction' m with m ih
  · dsimp [iota_seq]
  · dsimp [iota_seq]
    rw [← LinearMap.comp_assoc]
    have hcomm : (psi (n + (m + 1))).comp (iota (n + m)) = psi (n + m) := by
      simpa only [Nat.add_succ] using psi_comm (n + m)
    rw [hcomm]
    exact ih

/-- **Theorem: Generic Colimit Trace Commutativity**
    For any linear evaluation functional `psi_trace : A_inf →ₗ[B] B` on the colimit space,
    evaluating `psi_trace` on the $m$-step colimit image $\psi(n+m)(\text{iota\_seq } n m x)$
    is identically equal to evaluating it at stage $n$: $\psi_{\text{trace}}(\psi n x)$. -/
theorem colimit_trace_comm (psi_trace : A_inf →ₗ[B] B) (n m : ℕ) (x : A n) :
    psi_trace (psi (n + m) (iota_seq A iota n m x)) = psi_trace (psi n x) := by
  have h_comp := psi_comp_iota_seq A iota A_inf psi psi_comm n m
  have h_eval := congr_arg (fun (f : A n →ₗ[B] A_inf) => psi_trace (f x)) h_comp
  exact h_eval

variable (colimit_kernel : ∀ (n : ℕ) (x : A n), psi n x = 0 → ∃ m, iota_seq A iota n m x = 0)

include colimit_kernel

omit psi_comm in
/-- Legacy name for the algebraic predicate that every finite-stage iterate
remains nonzero. No topology is present in this definition. -/
def IsTopologicallyProtected (n : ℕ) (x : A n) : Prop :=
  ∀ m, iota_seq A iota n m x ≠ 0

omit psi_comm in
/-- Under the explicit kernel-lifting hypothesis, stagewise nonvanishing
implies nonvanishing of the target map. This is conditional algebraic transport,
not a universal-property or analytic colimit theorem. -/
theorem protected_states_survive_colimit (n : ℕ) (x : A n)
    (h_prot : IsTopologicallyProtected A iota n x) : psi n x ≠ 0 := by
  intro h_vanish
  have h_ex := colimit_kernel n x h_vanish
  rcases h_ex with ⟨m, hm⟩
  exact h_prot m hm

end TensorTowerColimit

