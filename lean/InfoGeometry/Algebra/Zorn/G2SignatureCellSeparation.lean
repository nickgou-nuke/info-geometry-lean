/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Algebra.Zorn.G2CorrectedCosetSignature
import InfoGeometry.Algebra.Zorn.G2QuotientOrbitSeparation

/-! Separate native Weyl double cosets using finite point-line signatures. -/
namespace InfoGeometry.Algebra.Zorn.G2SignatureCellSeparation

open InfoGeometry.OperatorAlgebra.G2TwoAutomorphismTheorem
open G2CorrectedCosetSignature G2QuotientOrbitSeparation
open G2TwoSylowSubgroup G2TwoPCSubgroupClosure
open G2TwoSylowPCGenerators
open G2ConcreteWeylG2 G2ConcreteWeyl G2FlagOrbitPartitionCertificate

private def pcTermInvFun (i : Fin 6) (b : Bool) (X : SplitOctF2) : SplitOctF2 :=
  if b then
    match i with
    | 0 => pc1Fun X
    | 1 => pc6Fun (pc2Fun X)
    | 2 => pc6Fun (pc3Fun X)
    | 3 => pc4Fun X
    | 4 => pc5Fun X
    | 5 => pc6Fun X
  else X

private theorem pcTerm_inv_apply (i : Fin 6) (b : Bool) (X : SplitOctF2) :
    ((pcTerm i b)⁻¹).1 X = pcTermInvFun i b X := by
  have hinv : ∀ Y, ((pcTerm i b)⁻¹).1 (pcTermFun i b Y) = Y := by
    intro Y
    rw [← pcTerm_apply i b Y]
    have := congrArg (fun f : SplitOctF2Aut => f.1 Y) (mul_inv_cancel (pcTerm i b))
    rw [aut_mul_apply] at this
    exact this
  have hcheck : ∀ Y, pcTermInvFun i b (pcTermFun i b Y) = Y := by
    intro Y
    cases b
    · rfl
    · fin_cases i
      · exact pc1_sq Y
      · exact G2TwoSylowPCAutomorphisms.pc2_inverse_left Y
      · exact G2TwoSylowPCAutomorphisms.pc3_inverse_left Y
      · exact pc4_sq Y
      · exact pc5_sq Y
      · exact pc6_sq Y
  have hbij : Function.Surjective (pcTermFun i b) := by
    intro Y
    exact ⟨pcTermInvFun i b Y, by
      cases b
      · rfl
      · fin_cases i
        · exact pc1_sq Y
        · exact G2TwoSylowPCAutomorphisms.pc2_inverse_right Y
        · exact G2TwoSylowPCAutomorphisms.pc3_inverse_right Y
        · exact pc4_sq Y
        · exact pc5_sq Y
        · exact pc6_sq Y⟩
  obtain ⟨Y, rfl⟩ := hbij X
  rw [hinv Y, hcheck Y]

private def pcWordInvFun6 (b0 b1 b2 b3 b4 b5 : Bool) (X : SplitOctF2) : SplitOctF2 :=
  pcTermInvFun 0 b0 (pcTermInvFun 1 b1 (pcTermInvFun 2 b2
    (pcTermInvFun 3 b3 (pcTermInvFun 4 b4 (pcTermInvFun 5 b5 X)))))

private theorem pcWord_inv_apply6 (e : PCWordExp) (X : SplitOctF2) :
    ((pcWord e)⁻¹).1 X =
      pcWordInvFun6 (e 0) (e 1) (e 2) (e 3) (e 4) (e 5) X := by
  rw [pcWord, pcWordInvFun6]
  repeat rw [mul_inv_rev]
  repeat rw [aut_mul_apply]
  repeat rw [pcTerm_inv_apply]

private noncomputable def cFun (X : SplitOctF2) : SplitOctF2 :=
  cycle012Equiv (swapCartanEquiv X)

private theorem c_pow_apply (n : Nat) (X : SplitOctF2) :
    (c ^ n).1 X = Nat.iterate cFun n X := by
  induction n generalizing X with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', aut_mul_apply, Function.iterate_succ_apply]
    rw [ih]
    rfl

private noncomputable def weylInvFun (p : ZMod 6 × Bool) (X : SplitOctF2) : SplitOctF2 :=
  let m := (6 - p.1.val) % 6
  if p.2 then swap01Equiv (Nat.iterate cFun m X)
  else Nat.iterate cFun m X

private theorem weylNF_inv_apply (p : ZMod 6 × Bool) (X : SplitOctF2) :
    ((weylNF p.1 p.2)⁻¹).1 X = weylInvFun p X := by
  rcases p with ⟨k, b⟩
  let i : Fin 6 := ⟨k.val, k.isLt⟩
  have hcinv : ((c ^ k.val)⁻¹).1 X = Nat.iterate cFun ((6 - k.val) % 6) X := by
    have hc := c_pow_inv_fin i
    change ((c ^ k.val)⁻¹).1 X = _
    rw [show (c ^ k.val)⁻¹ = c ^ ((6 - k.val) % 6) from hc]
    exact c_pow_apply _ X
  cases b
  · simp [weylNF, weylInvFun, hcinv]
  · simp only [weylNF, ↓reduceIte, mul_inv_rev, aut_mul_apply, weylInvFun]
    have hs : s⁻¹ = s := inv_eq_of_mul_eq_one_right s_sq
    rw [hs, hcinv]
    rfl

private def octCode (X : SplitOctF2) : Nat :=
  (if X.a then 1 else 0) + 2 * (
  (if X.b then 1 else 0) + 2 * (
  (if X.x0 then 1 else 0) + 2 * (
  (if X.x1 then 1 else 0) + 2 * (
  (if X.x2 then 1 else 0) + 2 * (
  (if X.y0 then 1 else 0) + 2 * (
  (if X.y1 then 1 else 0) + 2 * (if X.y2 then 1 else 0)))))))

private def sigPack (c4 c5 c45 : Nat) : Nat :=
  c4 * 65536 + min c5 c45 * 256 + max c5 c45

private noncomputable def sigCodeOfAut (g : SplitOctF2Aut) : Nat :=
  sigPack
    (octCode ((g⁻¹).1 (basis8 4)))
    (octCode ((g⁻¹).1 (basis8 5)))
    (octCode ((g⁻¹).1 (add (basis8 4) (basis8 5))))

private theorem sigCodeOfAut_eq_of_cosetSignature_eq {g h : SplitOctF2Aut}
    (hc : cosetSignature g = cosetSignature h) :
    sigCodeOfAut g = sigCodeOfAut h := by
  have h1 : (g⁻¹).1 (basis8 4) = (h⁻¹).1 (basis8 4) := congrArg Prod.fst hc
  have h2 : companionPair.image (g⁻¹).1 = companionPair.image (h⁻¹).1 := congrArg Prod.snd hc
  simp only [companionPair, Finset.image_insert, Finset.image_singleton] at h2
  have h2c : ({octCode ((g⁻¹).1 (basis8 5)),
        octCode ((g⁻¹).1 (add (basis8 4) (basis8 5)))} : Finset Nat) =
      ({octCode ((h⁻¹).1 (basis8 5)),
        octCode ((h⁻¹).1 (add (basis8 4) (basis8 5)))} : Finset Nat) := by
    have himg := congrArg (Finset.image octCode) h2
    simpa only [Finset.image_insert, Finset.image_singleton] using himg
  set b1 := octCode ((g⁻¹).1 (basis8 5))
  set c1 := octCode ((g⁻¹).1 (add (basis8 4) (basis8 5)))
  set b2 := octCode ((h⁻¹).1 (basis8 5))
  set c2 := octCode ((h⁻¹).1 (add (basis8 4) (basis8 5)))
  have hb1 : b1 = b2 ∨ b1 = c2 := by
    have : b1 ∈ ({b1, c1} : Finset Nat) := by simp
    rw [h2c] at this
    simpa only [Finset.mem_insert, Finset.mem_singleton] using this
  have hc1 : c1 = b2 ∨ c1 = c2 := by
    have : c1 ∈ ({b1, c1} : Finset Nat) := by simp
    rw [h2c] at this
    simpa only [Finset.mem_insert, Finset.mem_singleton] using this
  have hb2 : b2 = b1 ∨ b2 = c1 := by
    have : b2 ∈ ({b2, c2} : Finset Nat) := by simp
    rw [← h2c] at this
    simpa only [Finset.mem_insert, Finset.mem_singleton] using this
  have hc2 : c2 = b1 ∨ c2 = c1 := by
    have : c2 ∈ ({b2, c2} : Finset Nat) := by simp
    rw [← h2c] at this
    simpa only [Finset.mem_insert, Finset.mem_singleton] using this
  have hmin : min b1 c1 = min b2 c2 := by omega
  have hmax : max b1 c1 = max b2 c2 := by omega
  unfold sigCodeOfAut sigPack
  change octCode ((g⁻¹).1 (basis8 4)) * 65536 + min b1 c1 * 256 + max b1 c1 =
    octCode ((h⁻¹).1 (basis8 4)) * 65536 + min b2 c2 * 256 + max b2 c2
  rw [congrArg octCode h1, hmin, hmax]

private noncomputable def rhsSigCode (l : Fin 12) : Nat :=
  let p := orbitWeyl l
  sigPack
    (octCode (weylInvFun p (basis8 4)))
    (octCode (weylInvFun p (basis8 5)))
    (octCode (weylInvFun p (add (basis8 4) (basis8 5))))

private theorem sigCodeOfAut_orbitWeyl (l : Fin 12) :
    sigCodeOfAut (orbitWeylRepresentative l) = rhsSigCode l := by
  simp only [sigCodeOfAut, rhsSigCode, orbitWeylRepresentative, weylNF_inv_apply]

private theorem sigCodeOfAut_pc_orbit (k : Fin 12) (a : PCWordExp) :
    sigCodeOfAut (pcWord a * orbitWeylRepresentative k) =
      sigPack
        (octCode (pcWordInvFun6 (a 0) (a 1) (a 2) (a 3) (a 4) (a 5)
          (weylInvFun (orbitWeyl k) (basis8 4))))
        (octCode (pcWordInvFun6 (a 0) (a 1) (a 2) (a 3) (a 4) (a 5)
          (weylInvFun (orbitWeyl k) (basis8 5))))
        (octCode (pcWordInvFun6 (a 0) (a 1) (a 2) (a 3) (a 4) (a 5)
          (weylInvFun (orbitWeyl k) (add (basis8 4) (basis8 5))))) := by
  simp only [sigCodeOfAut, orbitWeylRepresentative, mul_inv_rev, aut_mul_apply,
    pcWord_inv_apply6, weylNF_inv_apply]

private def allBool (p : Bool → Bool) : Bool := p false && p true

private theorem allBool_spec (p : Bool → Bool) (h : allBool p = true) (b : Bool) :
    p b = true := by
  dsimp [allBool] at h
  rw [Bool.and_eq_true] at h
  cases b
  · exact h.1
  · exact h.2

private def allBool6 (p : Bool → Bool → Bool → Bool → Bool → Bool → Bool) : Bool :=
  allBool fun b0 => allBool fun b1 => allBool fun b2 =>
  allBool fun b3 => allBool fun b4 => allBool fun b5 => p b0 b1 b2 b3 b4 b5

private theorem allBool6_spec (p : Bool → Bool → Bool → Bool → Bool → Bool → Bool)
    (h : allBool6 p = true) (b0 b1 b2 b3 b4 b5 : Bool) :
    p b0 b1 b2 b3 b4 b5 = true :=
  allBool_spec _ (allBool_spec _ (allBool_spec _ (allBool_spec _
    (allBool_spec _ (allBool_spec _ h b0) b1) b2) b3) b4) b5

private def allFin12 (p : Fin 12 → Bool) : Bool :=
  p 0 && p 1 && p 2 && p 3 && p 4 && p 5 &&
  p 6 && p 7 && p 8 && p 9 && p 10 && p 11

private theorem allFin12_spec (p : Fin 12 → Bool) (h : allFin12 p = true) (k : Fin 12) :
    p k = true := by
  dsimp [allFin12] at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩
  fin_cases k <;> assumption

private noncomputable def sepCheck : Bool :=
  allFin12 fun k =>
    let p := orbitWeyl k
    let x4 := weylInvFun p (basis8 4)
    let x5 := weylInvFun p (basis8 5)
    let x45 := weylInvFun p (add (basis8 4) (basis8 5))
    allBool6 fun b0 b1 b2 b3 b4 b5 =>
      let code := sigPack
        (octCode (pcWordInvFun6 b0 b1 b2 b3 b4 b5 x4))
        (octCode (pcWordInvFun6 b0 b1 b2 b3 b4 b5 x5))
        (octCode (pcWordInvFun6 b0 b1 b2 b3 b4 b5 x45))
      allFin12 fun l => (k == l) || (code != rhsSigCode l)

private theorem sepCheck_true : sepCheck = true := by decide

theorem signature_anchor_separation :
    ∀ (k l : Fin 12) (a : PCWordExp),
      cosetSignature (pcWord a * orbitWeylRepresentative k) =
        cosetSignature (orbitWeylRepresentative l) → k = l := by
  intro k l a hc
  have hcode := sigCodeOfAut_eq_of_cosetSignature_eq hc
  rw [sigCodeOfAut_pc_orbit, sigCodeOfAut_orbitWeyl] at hcode
  have hsep := allFin12_spec _ (allBool6_spec _ (allFin12_spec _ sepCheck_true k)
    (a 0) (a 1) (a 2) (a 3) (a 4) (a 5)) l
  rw [hcode] at hsep
  simpa using hsep

theorem quotient_orbits_disjoint {k l : Fin 12} (hkl : k ≠ l) :
    Disjoint
      (G2BNPair.quotientOrbit unipotentSubgroup (orbitWeylRepresentative k))
      (G2BNPair.quotientOrbit unipotentSubgroup (orbitWeylRepresentative l)) := by
  apply quotientOrbit_disjoint_of_pc_separation ?_ hkl
  intro k l hkl a c d h
  have ha : pcWord a ∈ unipotentSubgroup := ⟨a, rfl⟩
  have hc : pcWord c ∈ unipotentSubgroup := ⟨c, rfl⟩
  obtain ⟨e, he⟩ := unipotentSubgroup.mul_mem
    (unipotentSubgroup.inv_mem hc) ha
  have heq : orbitWeylRepresentative l =
      (pcWord e * orbitWeylRepresentative k) * pcWord d := by
    rw [he]
    calc orbitWeylRepresentative l =
        (pcWord c)⁻¹ * (pcWord c * orbitWeylRepresentative l) := by group
      _ = _ := by rw [h]; group
  have hs := congrArg cosetSignature heq
  rw [cosetSignature_mul_right _ (show pcWord d ∈ unipotentSubgroup from ⟨d, rfl⟩)] at hs
  exact hkl (signature_anchor_separation k l e hs.symm)

theorem cells_disjoint {k l : Fin 12} (hkl : k ≠ l) :
    Disjoint
      (G2TwoBruhatClassification.concreteBruhatCell (orbitWeylRepresentative k))
      (G2TwoBruhatClassification.concreteBruhatCell (orbitWeylRepresentative l)) :=
  G2TwoBruhatClassification.concreteBruhatCell_disjoint_of_quotientOrbit_separation
    _ _ (quotient_orbits_disjoint hkl)

end InfoGeometry.Algebra.Zorn.G2SignatureCellSeparation
