/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Lean.Data.Json
import InfoGeometry.Synthesis.DrazinCoreCartanNoetherBridge
import InfoGeometry.Categorical.Erlangen2FunctorOntology
import InfoGeometry.Orthogonal.O55SubgroupsAndComplexObstruction
import InfoGeometry.SuperGrassmannian.QuantizedSuperGrassmannianSeamBridge
import InfoGeometry.SuperGrassmannian.SuperMetriplecticGrassmannian
import InfoGeometry.Synthesis.ManyNucleonFockSymmetryBridge
import InfoGeometry.Nuclear.IsobaricMultipletIMMEAndGarveyKelson
import InfoGeometry.Physics.Cl55WignerSU4Embedding
import InfoGeometry.Nuclear.IsospinNambuFourBlockDoubling
import InfoGeometry.Nuclear.NeutronStabilizationPauliCartanBridge
import InfoGeometry.Krein.DoubleRealKreinGrading
import InfoGeometry.Synthesis.ErlangenNuclearSpacetimeBridge
import InfoGeometry.Superalgebra.FiveGradedSuperalgebraFamilies
import InfoGeometry.Synthesis.FiveGradedPart2Invariants
import InfoGeometry.Quantization.ParaKahlerSuperGrassmannianKilling

/-!
# Nuclear Phylogeny Matrix (Typed Representation Table)

Machine-checkable Erlangen 2.0 phylogeny matrix encoding:
1. All 4 algebraic/representation carriers (`Cl(5,5)`, `R^{4N}`, `Lambda•H1`, `Gr(p|q)`),
2. All 6 phylogeny edge kinds (`inclusion`, `contraction`, `real_form_twist`, `doubling`,
   `classical_limit`, `no_go`),
3. All mandatory symmetry nodes, generators (tied to exact carriers, Cartan/parity/Casimir
   invariants, and breaking terms), and all 6 symmetry-breaking terms (`m_n - m_p`, `V_C`,
   `V_{ls}`, `Δ_{T=1}/Δ_{T=0}`, `Q_rad`, `1 - R_p`),
4. Single-source-of-truth `ToJson` / `FromJson` serialization (`schema_version = "1.0.0"`)
   mirrored identically to `data/nuclear/nuclear_phylogeny_matrix.json` and `/home/goutev/ge64-model`,
5. Kernel-checked structural consistency theorems and direct witness citations to owner Lean theorems.
-/

set_option autoImplicit false

namespace InfoGeometry.Synthesis.NuclearPhylogenyMatrix

open Lean

-- ============================================================================
-- Section 1: Schema Types, Json Codecs & Trap T17 Constructive Inhabitants
-- ============================================================================

/-- Exact algebraic / geometric representation carrier for a symmetry node or generator. -/
inductive CarrierKind where
  | cl55
  | r4n
  | fock
  | grassmannian
  deriving DecidableEq, Repr

instance : Inhabited CarrierKind := ⟨.cl55⟩

def CarrierKind.toJsonString : CarrierKind → String
  | .cl55 => "Cl(5,5)"
  | .r4n => "R^{4N}"
  | .fock => "Lambda•H1"
  | .grassmannian => "Gr(p|q)"

def CarrierKind.fromJsonString? : String → Except String CarrierKind
  | "Cl(5,5)" => .ok .cl55
  | "R^{4N}" => .ok .r4n
  | "Lambda•H1" => .ok .fock
  | "Gr(p|q)" => .ok .grassmannian
  | s => .error s!"Unknown CarrierKind: {s}"

instance : ToJson CarrierKind where
  toJson c := Json.str c.toJsonString

instance : FromJson CarrierKind where
  fromJson? j := j.getStr? >>= CarrierKind.fromJsonString?

/-- Six phylogeny transformation / obstruction edge kinds. -/
inductive EdgeKind where
  | inclusion
  | contraction
  | real_form_twist
  | doubling
  | classical_limit
  | no_go
  deriving DecidableEq, Repr

instance : Inhabited EdgeKind := ⟨.inclusion⟩

def EdgeKind.toJsonString : EdgeKind → String
  | .inclusion => "inclusion"
  | .contraction => "contraction"
  | .real_form_twist => "real_form_twist"
  | .doubling => "doubling"
  | .classical_limit => "classical_limit"
  | .no_go => "no_go"

def EdgeKind.fromJsonString? : String → Except String EdgeKind
  | "inclusion" => .ok .inclusion
  | "contraction" => .ok .contraction
  | "real_form_twist" => .ok .real_form_twist
  | "doubling" => .ok .doubling
  | "classical_limit" => .ok .classical_limit
  | "no_go" => .ok .no_go
  | s => .error s!"Unknown EdgeKind: {s}"

instance : ToJson EdgeKind where
  toJson e := Json.str e.toJsonString

instance : FromJson EdgeKind where
  fromJson? j := j.getStr? >>= EdgeKind.fromJsonString?

private def optIntToJson : Option Int → Json
  | some n => toJson n
  | none => Json.null

private def optStrToJson : Option String → Json
  | some s => toJson s
  | none => Json.null

private def getOptIntField? (j : Json) (key : String) : Except String (Option Int) := do
  let v ← j.getObjVal? key
  if v.isNull then
    return none
  else
    let n ← fromJson? (α := Int) v
    return some n

private def getOptStrField? (j : Json) (key : String) : Except String (Option String) := do
  let v ← j.getObjVal? key
  if v.isNull then
    return none
  else
    let s ← fromJson? (α := String) v
    return some s

/-- A symmetry or representation node in the Erlangen 2.0 phylogeny graph. -/
structure SymmetryNode where
  id : String
  label : String
  carrier : CarrierKind
  dimension : Nat
  cartan_invariant : String
  parity_invariant : String
  casimir_invariant : String
  casimir_num : Option Int
  casimir_den : Option Int
  lean_owner : String
  deriving DecidableEq, Repr

instance : Inhabited SymmetryNode :=
  ⟨{ id := "default_node"
     label := "Default"
     carrier := .cl55
     dimension := 1
     cartan_invariant := "trivial"
     parity_invariant := "even"
     casimir_invariant := "0"
     casimir_num := none
     casimir_den := none
     lean_owner := "InfoGeometry" }⟩

instance : ToJson SymmetryNode where
  toJson n :=
    Json.mkObj
      [ ("id", toJson n.id)
      , ("label", toJson n.label)
      , ("carrier", toJson n.carrier)
      , ("dimension", toJson n.dimension)
      , ("cartan_invariant", toJson n.cartan_invariant)
      , ("parity_invariant", toJson n.parity_invariant)
      , ("casimir_invariant", toJson n.casimir_invariant)
      , ("casimir_num", optIntToJson n.casimir_num)
      , ("casimir_den", optIntToJson n.casimir_den)
      , ("lean_owner", toJson n.lean_owner)
      ]

instance : FromJson SymmetryNode where
  fromJson? j := do
    let id ← j.getObjValAs? String "id"
    let label ← j.getObjValAs? String "label"
    let carrier ← j.getObjValAs? CarrierKind "carrier"
    let dimension ← j.getObjValAs? Nat "dimension"
    let cartan_invariant ← j.getObjValAs? String "cartan_invariant"
    let parity_invariant ← j.getObjValAs? String "parity_invariant"
    let casimir_invariant ← j.getObjValAs? String "casimir_invariant"
    let casimir_num ← getOptIntField? j "casimir_num"
    let casimir_den ← getOptIntField? j "casimir_den"
    let lean_owner ← j.getObjValAs? String "lean_owner"
    return {
      id := id
      label := label
      carrier := carrier
      dimension := dimension
      cartan_invariant := cartan_invariant
      parity_invariant := parity_invariant
      casimir_invariant := casimir_invariant
      casimir_num := casimir_num
      casimir_den := casimir_den
      lean_owner := lean_owner
    }

/-- A directed phylogeny morphism / limit / obstruction edge between symmetry nodes. -/
structure PhylogenyEdge where
  id : String
  source : String
  target : String
  kind : EdgeKind
  functor_op : String
  description : String
  lean_theorem : String
  deriving DecidableEq, Repr

instance : Inhabited PhylogenyEdge :=
  ⟨{ id := "default_edge"
     source := "default_node"
     target := "default_node"
     kind := .inclusion
     functor_op := "Id"
     description := "Identity"
     lean_theorem := "InfoGeometry" }⟩

instance : ToJson PhylogenyEdge where
  toJson e :=
    Json.mkObj
      [ ("id", toJson e.id)
      , ("source", toJson e.source)
      , ("target", toJson e.target)
      , ("kind", toJson e.kind)
      , ("functor_op", toJson e.functor_op)
      , ("description", toJson e.description)
      , ("lean_theorem", toJson e.lean_theorem)
      ]

instance : FromJson PhylogenyEdge where
  fromJson? j := do
    let id ← j.getObjValAs? String "id"
    let source ← j.getObjValAs? String "source"
    let target ← j.getObjValAs? String "target"
    let kind ← j.getObjValAs? EdgeKind "kind"
    let functor_op ← j.getObjValAs? String "functor_op"
    let description ← j.getObjValAs? String "description"
    let lean_theorem ← j.getObjValAs? String "lean_theorem"
    return {
      id := id
      source := source
      target := target
      kind := kind
      functor_op := functor_op
      description := description
      lean_theorem := lean_theorem
    }

/-- A symmetry generator tied to a concrete carrier, invariants, and breaking term. -/
structure GeneratorEntry where
  id : String
  symmetry_id : String
  generator_name : String
  carrier : CarrierKind
  cartan_weight : String
  parity : String
  casimir_contribution : String
  breaking_term_id : Option String
  lean_decl : String
  deriving DecidableEq, Repr

instance : Inhabited GeneratorEntry :=
  ⟨{ id := "default_gen"
     symmetry_id := "default_node"
     generator_name := "X"
     carrier := .cl55
     cartan_weight := "0"
     parity := "even"
     casimir_contribution := "0"
     breaking_term_id := none
     lean_decl := "InfoGeometry" }⟩

instance : ToJson GeneratorEntry where
  toJson g :=
    Json.mkObj
      [ ("id", toJson g.id)
      , ("symmetry_id", toJson g.symmetry_id)
      , ("generator_name", toJson g.generator_name)
      , ("carrier", toJson g.carrier)
      , ("cartan_weight", toJson g.cartan_weight)
      , ("parity", toJson g.parity)
      , ("casimir_contribution", toJson g.casimir_contribution)
      , ("breaking_term_id", optStrToJson g.breaking_term_id)
      , ("lean_decl", toJson g.lean_decl)
      ]

instance : FromJson GeneratorEntry where
  fromJson? j := do
    let id ← j.getObjValAs? String "id"
    let symmetry_id ← j.getObjValAs? String "symmetry_id"
    let generator_name ← j.getObjValAs? String "generator_name"
    let carrier ← j.getObjValAs? CarrierKind "carrier"
    let cartan_weight ← j.getObjValAs? String "cartan_weight"
    let parity ← j.getObjValAs? String "parity"
    let casimir_contribution ← j.getObjValAs? String "casimir_contribution"
    let breaking_term_id ← getOptStrField? j "breaking_term_id"
    let lean_decl ← j.getObjValAs? String "lean_decl"
    return {
      id := id
      symmetry_id := symmetry_id
      generator_name := generator_name
      carrier := carrier
      cartan_weight := cartan_weight
      parity := parity
      casimir_contribution := casimir_contribution
      breaking_term_id := breaking_term_id
      lean_decl := lean_decl
    }

/-- A physical/algebraic symmetry-breaking mechanism linking parent symmetry to stabilizer. -/
structure SymmetryBreakingEntry where
  id : String
  symbol : String
  broken_symmetry : String
  preserved_subgroup : String
  target_carrier : CarrierKind
  lean_theorem : String
  deriving DecidableEq, Repr

instance : Inhabited SymmetryBreakingEntry :=
  ⟨{ id := "default_break"
     symbol := "delta"
     broken_symmetry := "default_node"
     preserved_subgroup := "default_node"
     target_carrier := .fock
     lean_theorem := "InfoGeometry" }⟩

instance : ToJson SymmetryBreakingEntry where
  toJson b :=
    Json.mkObj
      [ ("id", toJson b.id)
      , ("symbol", toJson b.symbol)
      , ("broken_symmetry", toJson b.broken_symmetry)
      , ("preserved_subgroup", toJson b.preserved_subgroup)
      , ("target_carrier", toJson b.target_carrier)
      , ("lean_theorem", toJson b.lean_theorem)
      ]

instance : FromJson SymmetryBreakingEntry where
  fromJson? j := do
    let id ← j.getObjValAs? String "id"
    let symbol ← j.getObjValAs? String "symbol"
    let broken_symmetry ← j.getObjValAs? String "broken_symmetry"
    let preserved_subgroup ← j.getObjValAs? String "preserved_subgroup"
    let target_carrier ← j.getObjValAs? CarrierKind "target_carrier"
    let lean_theorem ← j.getObjValAs? String "lean_theorem"
    return {
      id := id
      symbol := symbol
      broken_symmetry := broken_symmetry
      preserved_subgroup := preserved_subgroup
      target_carrier := target_carrier
      lean_theorem := lean_theorem
    }

/-- Typed Erlangen 2.0 Nuclear Phylogeny Table (single source of truth for Lean + JSON + Julia). -/
structure NuclearPhylogenyTable where
  schema_version : String
  carriers : List CarrierKind
  edge_kinds : List EdgeKind
  nodes : List SymmetryNode
  edges : List PhylogenyEdge
  generators : List GeneratorEntry
  breaking_terms : List SymmetryBreakingEntry
  deriving DecidableEq, Repr

instance : Inhabited NuclearPhylogenyTable :=
  ⟨{ schema_version := "1.0.0"
     carriers := [.cl55, .r4n, .fock, .grassmannian]
     edge_kinds := [.inclusion, .contraction, .real_form_twist, .doubling, .classical_limit, .no_go]
     nodes := []
     edges := []
     generators := []
     breaking_terms := [] }⟩

instance : ToJson NuclearPhylogenyTable where
  toJson t :=
    Json.mkObj
      [ ("schema_version", toJson t.schema_version)
      , ("carriers", toJson t.carriers)
      , ("edge_kinds", toJson t.edge_kinds)
      , ("nodes", toJson t.nodes)
      , ("edges", toJson t.edges)
      , ("generators", toJson t.generators)
      , ("breaking_terms", toJson t.breaking_terms)
      ]

instance : FromJson NuclearPhylogenyTable where
  fromJson? j := do
    let schema_version ← j.getObjValAs? String "schema_version"
    let carriers ← j.getObjValAs? (List CarrierKind) "carriers"
    let edge_kinds ← j.getObjValAs? (List EdgeKind) "edge_kinds"
    let nodes ← j.getObjValAs? (List SymmetryNode) "nodes"
    let edges ← j.getObjValAs? (List PhylogenyEdge) "edges"
    let generators ← j.getObjValAs? (List GeneratorEntry) "generators"
    let breaking_terms ← j.getObjValAs? (List SymmetryBreakingEntry) "breaking_terms"
    return {
      schema_version := schema_version
      carriers := carriers
      edge_kinds := edge_kinds
      nodes := nodes
      edges := edges
      generators := generators
      breaking_terms := breaking_terms
    }

-- ============================================================================
-- Section 2: Canonical `nuclearPhylogenyMatrix` (Single Source of Truth)
-- ============================================================================

def nuclearPhylogenyMatrix : NuclearPhylogenyTable :=
  { schema_version := "1.0.0"
    carriers := [.cl55, .r4n, .fock, .grassmannian]
    edge_kinds :=
      [ .inclusion
      , .contraction
      , .real_form_twist
      , .doubling
      , .classical_limit
      , .no_go
      ]
    nodes :=
      [ { id := "cl55_algebra"
          label := "Cl(5,5)"
          carrier := .cl55
          dimension := 1024
          cartan_invariant := "Cl(5,5) ≅ M_{32}(ℝ), split signature (5,5)"
          parity_invariant := "ℤ₂ Clifford volume Γ₁..₁₀"
          casimir_invariant := "C₂(so(5,5)) bilinear Killing"
          casimir_num := none
          casimir_den := none
          lean_owner := "InfoGeometry.Clifford.Cl55Matrix32SpinLieEquiv" }
      , { id := "cl44_cl11_tensor"
          label := "Cl(4,4) ⊗ Cl(1,1)"
          carrier := .cl55
          dimension := 1024
          cartan_invariant := "Bott periodicity step Cl(4,4) ⊗ Cl(1,1) ≃ Cl(5,5)"
          parity_invariant := "Γ₁₁ = e₊ e₋ (Γ₁₁² = +1)"
          casimir_invariant := "Cl(1,1) ≅ M₂(ℝ) tensor trace"
          casimir_num := none
          casimir_den := none
          lean_owner := "InfoGeometry.Krein.DoubleRealKreinGrading" }
      , { id := "o55_group"
          label := "O(5,5)"
          carrier := .cl55
          dimension := 45
          cartan_invariant := "indefinite orthogonal signature (5,5)"
          parity_invariant := "det ∈ {±1}, sig⁺ = 5 (odd)"
          casimir_invariant := "splitMetric invariance Jᵀ η J = η"
          casimir_num := none
          casimir_den := none
          lean_owner := "InfoGeometry.Orthogonal.O55SubgroupsAndComplexObstruction" }
      , { id := "so55_lie"
          label := "SO(5,5)"
          carrier := .cl55
          dimension := 45
          cartan_invariant := "Cartan split so(5) ⊕ so(5) ⊕ p (20 + 25)"
          parity_invariant := "even Clifford bivectors Cl²(5,5)"
          casimir_invariant := "C₂(so(5,5)) split Killing"
          casimir_num := none
          casimir_den := none
          lean_owner := "InfoGeometry.Superalgebra.FiveGradedSuperalgebraFamilies" }
      , { id := "so10_lie"
          label := "SO(10)"
          carrier := .cl55
          dimension := 45
          cartan_invariant := "compact real form of so(5,5)_ℂ"
          parity_invariant := "Euclidean signature (10,0)"
          casimir_invariant := "C₂(so(10)) compact Killing"
          casimir_num := none
          casimir_den := none
          lean_owner := "InfoGeometry.Orthogonal.O55SubgroupsAndComplexObstruction" }
      , { id := "gl5c_levi"
          label := "GL(5,ℂ)"
          carrier := .cl55
          dimension := 50
          cartan_invariant := "Witt parabolic 3-grading 10* ⊕ (sl(5) ⊕ ℝ) ⊕ 10"
          parity_invariant := "Grade 0 under Z_Witt"
          casimir_invariant := "U(1) hypercharge Y = diag(-1/3,-1/3,-1/3,1/2,1/2)"
          casimir_num := none
          casimir_den := none
          lean_owner := "InfoGeometry.Orthogonal.O55ParaKahlerComplexSMBridge" }
      , { id := "su3_color"
          label := "SU(3)_c"
          carrier := .cl55
          dimension := 8
          cartan_invariant := "rank-2 Cartan (λ₃, λ₈) in 3+2 Georgi–Glashow split"
          parity_invariant := "color-singlet neutral gluon subalgebra"
          casimir_invariant := "C₂(SU(3)_c) = 4/3 (fundamental)"
          casimir_num := some 4
          casimir_den := some 3
          lean_owner := "InfoGeometry.Physics.Cl55WignerSU4Embedding" }
      , { id := "so13_lorentz"
          label := "SO(1,3)"
          carrier := .cl55
          dimension := 6
          cartan_invariant := "Cartan split so(3) ⊕ ℝ³ (rotations J, boosts K)"
          parity_invariant := "even Lorentz spinor sector"
          casimir_invariant := "P² and W² = -M² s(s+1)"
          casimir_num := none
          casimir_den := none
          lean_owner := "InfoGeometry.Synthesis.ErlangenNuclearSpacetimeBridge" }
      , { id := "so23_ads4"
          label := "SO(2,3)"
          carrier := .cl55
          dimension := 10
          cartan_invariant := "AdS₄ Cartan split so(1,3) ⊕ ℝ^{1,3}"
          parity_invariant := "even bosonic subalgebra of OSp(1|4)"
          casimir_invariant := "C₂(so(2,3)) = E₀(E₀-3) + s(s+1)"
          casimir_num := none
          casimir_den := none
          lean_owner := "InfoGeometry.Superalgebra.FiveGradedSuperalgebraFamilies" }
      , { id := "poincare_13"
          label := "Poincaré(1,3)"
          carrier := .cl55
          dimension := 10
          cartan_invariant := "ISO(1,3) = so(1,3) ⋉ ℝ^{1,3} (c → 0 contraction)"
          parity_invariant := "grade 0 Lorentz ⊕ grade +2 translations"
          casimir_invariant := "P² = M², W² = -M² s(s+1)"
          casimir_num := none
          casimir_den := none
          lean_owner := "InfoGeometry.Synthesis.ErlangenNuclearSpacetimeBridge" }
      , { id := "krein_4n"
          label := "ℝ^{4N} (Krein doubled)"
          carrier := .r4n
          dimension := 4
          cartan_invariant := "doubled Krein signature (2N, 2N), J² = -1"
          parity_invariant := "ℤ₂ × ℤ₂ commuting (τ₃, σ₃)"
          casimir_invariant := "Krein-unitary Cayley norm R K Rᵀ = K"
          casimir_num := none
          casimir_den := none
          lean_owner := "InfoGeometry.Krein.DoubleRealKreinGrading" }
      , { id := "nambu_pn_2n"
          label := "Nambu (p,n) 2N×2N"
          carrier := .r4n
          dimension := 2
          cartan_invariant := "single-species Bogoliubov particle-hole split"
          parity_invariant := "η_Nambu particle-hole anti-involution"
          casimir_invariant := "quasiparticle trace pairing"
          casimir_num := none
          casimir_den := none
          lean_owner := "InfoGeometry.Nuclear.IsospinNambuFourBlockDoubling" }
      , { id := "nambu_4n"
          label := "Nambu 4N×4N"
          carrier := .r4n
          dimension := 4
          cartan_invariant := "4-block pn-Nambu with T=1 and T=0 pairing"
          parity_invariant := "chargeConj4 * conj(H) * chargeConj4 = -H"
          casimir_invariant := "pn-Nambu trace-zero sum rule"
          casimir_num := none
          casimir_den := none
          lean_owner := "InfoGeometry.Nuclear.IsospinNambuFourBlockDoubling" }
      , { id := "nambu_z2"
          label := "ℤ₂ (Nambu parity)"
          carrier := .r4n
          dimension := 1
          cartan_invariant := "discrete number parity (-1)^N"
          parity_invariant := "ℤ₂ Bogoliubov fermion parity"
          casimir_invariant := "number-parity projector"
          casimir_num := none
          casimir_den := none
          lean_owner := "InfoGeometry.Nuclear.IsospinNambuFourBlockDoubling" }
      , { id := "drazin_core"
          label := "Core_D (P_core A P_core)"
          carrier := .r4n
          dimension := 4
          cartan_invariant := "Peirce corner CoreAlgebra P_core with [P_core, I₀]=0"
          parity_invariant := "zero radical leakage Q_rad * coreD X = 0"
          casimir_invariant := "coreD preserves UnifiedCartan & Noether charges"
          casimir_num := none
          casimir_den := none
          lean_owner := "InfoGeometry.Synthesis.DrazinCoreCartanNoetherBridge" }
      , { id := "pure_hfb_state"
          label := "Pure HFB State [R, ∇S]=0"
          carrier := .r4n
          dimension := 4
          cartan_invariant := "idempotent density R² = R"
          parity_invariant := "spectral commutant [R, f(R)] = 0"
          casimir_invariant := "Tr(R²) = Tr(R) pure-state obstruction"
          casimir_num := none
          casimir_den := none
          lean_owner := "InfoGeometry.SuperGrassmannian.SuperMetriplecticGrassmannian" }
      , { id := "wigner_su4"
          label := "SU(4)_Wigner"
          carrier := .fock
          dimension := 15
          cartan_invariant := "rank-3 Cartan (S₃, T₃, Y₃₃) on spin-isospin ℂ⁴"
          parity_invariant := "even Fock number-conserving 1-body lift"
          casimir_invariant := "C₂(SU(4)) = 15/4 on 1-nucleon"
          casimir_num := some 15
          casimir_den := some 4
          lean_owner := "InfoGeometry.Physics.Cl55WignerSU4Embedding" }
      , { id := "su2_isospin"
          label := "SU(2)_T"
          carrier := .fock
          dimension := 3
          cartan_invariant := "rank-1 Cartan T₃ = (Z - N)/2"
          parity_invariant := "charge-symmetric (p ↔ n)"
          casimir_invariant := "T² = T(T+1), 3/4 on 1-nucleon"
          casimir_num := some 3
          casimir_den := some 4
          lean_owner := "InfoGeometry.Synthesis.ManyNucleonFockSymmetryBridge" }
      , { id := "su2_spin"
          label := "SU(2)_S"
          carrier := .fock
          dimension := 3
          cartan_invariant := "rank-1 Cartan S₃"
          parity_invariant := "spin-1/2 double cover"
          casimir_invariant := "S² = S(S+1), 3/4 on 1-nucleon"
          casimir_num := some 3
          casimir_den := some 4
          lean_owner := "InfoGeometry.Synthesis.ManyNucleonFockSymmetryBridge" }
      , { id := "u1_t3"
          label := "U(1)_{T_3}"
          carrier := .fock
          dimension := 1
          cartan_invariant := "diagonal T₃ = (N_p - N_n)/2"
          parity_invariant := "abelian charge-difference symmetry"
          casimir_invariant := "T₃²"
          casimir_num := none
          casimir_den := none
          lean_owner := "InfoGeometry.Synthesis.ManyNucleonFockSymmetryBridge" }
      , { id := "u1_z_u1_n"
          label := "U(1)_Z × U(1)_N"
          carrier := .fock
          dimension := 2
          cartan_invariant := "separately conserved proton Z and neutron N"
          parity_invariant := "block-diagonal in (p,n)"
          casimir_invariant := "(Z, N) number charges"
          casimir_num := none
          casimir_den := none
          lean_owner := "InfoGeometry.Nuclear.IsobaricMultipletIMMEAndGarveyKelson" }
      , { id := "u1_n"
          label := "U(1)_N"
          carrier := .fock
          dimension := 1
          cartan_invariant := "total baryon/nucleon number N"
          parity_invariant := "global U(1) phase"
          casimir_invariant := "N²"
          casimir_num := none
          casimir_den := none
          lean_owner := "InfoGeometry.Synthesis.ManyNucleonFockSymmetryBridge" }
      , { id := "pauli_fock_vac"
          label := "Pauli-Blocked Fock Vacuum"
          carrier := .fock
          dimension := 1
          cartan_invariant := "occupied proton projector R_p² = R_p"
          parity_invariant := "(1 - R_p) O_β R_n = 0"
          casimir_invariant := "Pauli barrier log-determinant"
          casimir_num := none
          casimir_den := none
          lean_owner := "InfoGeometry.Nuclear.NeutronStabilizationPauliCartanBridge" }
      , { id := "sl41_super"
          label := "SL(4|1)"
          carrier := .grassmannian
          dimension := 24
          cartan_invariant := "5-graded (2|1|2) split 4 ⊕ 4 ⊕ 8 ⊕ 4 ⊕ 4"
          parity_invariant := "Γ₅ supertrace parity STr = 0"
          casimir_invariant := "det(Cartan Gram) = -64"
          casimir_num := some (-64)
          casimir_den := some 1
          lean_owner := "InfoGeometry.Superalgebra.FiveGradedSuperalgebraFamilies" }
      , { id := "su221_super"
          label := "SU(2,2|1)"
          carrier := .grassmannian
          dimension := 24
          cartan_invariant := "H₂₂₁ super-Hermitian real form of sl(4|1)"
          parity_invariant := "Γ₅ super-adjoint involution"
          casimir_invariant := "STr(Z²)=4, STr(J₃²)=4, STr(K₃²)=-4"
          casimir_num := none
          casimir_den := none
          lean_owner := "InfoGeometry.Superalgebra.FiveGradedSuperalgebraFamilies" }
      , { id := "osp14_super"
          label := "OSp(1|4)"
          carrier := .grassmannian
          dimension := 14
          cartan_invariant := "5-graded (2|1|2) split 3 ⊕ 2 ⊕ 4 ⊕ 2 ⊕ 3"
          parity_invariant := "orthosymplectic supertranspose G_osp"
          casimir_invariant := "intrinsic g₀ Cartan Gram det = 16"
          casimir_num := some 16
          casimir_den := some 1
          lean_owner := "InfoGeometry.Superalgebra.FiveGradedSuperalgebraFamilies" }
      , { id := "superpoincare"
          label := "SuperPoincaré"
          carrier := .grassmannian
          dimension := 14
          cartan_invariant := "5-graded (2|1|2) split 0 ⊕ 0 ⊕ 6 ⊕ 4 ⊕ 4"
          parity_invariant := "odd supercharges Q ∈ g₊₁, nilpotent P ∈ g₊₂"
          casimir_invariant := "P² and W² (grade +2 ideal STr(P_μ P_ν)=0)"
          casimir_num := some 0
          casimir_den := some 1
          lean_owner := "InfoGeometry.Superalgebra.FiveGradedSuperalgebraFamilies" }
      , { id := "parakahler_gr"
          label := "ParaKähler (ε=+1)"
          carrier := .grassmannian
          dimension := 8
          cartan_invariant := "I₀² = +1 split para-complex Grassmannian"
          parity_invariant := "Lagrangian Witt polarization P₊ ⊕ P₋"
          casimir_invariant := "Berezinian potential Φ₀ = -log|Ber|"
          casimir_num := none
          casimir_den := none
          lean_owner := "InfoGeometry.Quantization.ParaKahlerSuperGrassmannianKilling" }
      , { id := "kahler_gr"
          label := "Kähler (ε=-1)"
          carrier := .grassmannian
          dimension := 8
          cartan_invariant := "(i I₀)² = -1 unitary complex Grassmannian"
          parity_invariant := "Hermitian complex polarization"
          casimir_invariant := "Kähler BKM Fisher metric"
          casimir_num := none
          casimir_den := none
          lean_owner := "InfoGeometry.Quantization.ParaKahlerSuperGrassmannianKilling" }
      , { id := "weyl_moyal_hbar"
          label := "Weyl-Moyal ⋆_ℏ"
          carrier := .grassmannian
          dimension := 4
          cartan_invariant := "4D symplectic star product parameter ℏ"
          parity_invariant := "noncommutative Moyal star commutator"
          casimir_invariant := "O(ℏ) first-order Poisson bracket"
          casimir_num := none
          casimir_den := none
          lean_owner := "InfoGeometry.SuperGrassmannian.QuantizedSuperGrassmannianSeamBridge" }
      , { id := "poisson_4d"
          label := "Poisson 4D"
          carrier := .grassmannian
          dimension := 4
          cartan_invariant := "classical 4D Darboux Poisson algebra (ℏ → 0)"
          parity_invariant := "commutative pointwise multiplication"
          casimir_invariant := "symplectic Liouville invariants"
          casimir_num := none
          casimir_den := none
          lean_owner := "InfoGeometry.SuperGrassmannian.QuantizedSuperGrassmannianSeamBridge" }
      , { id := "quantum_torus_theta"
          label := "Quantum Torus 𝕋²_θ"
          carrier := .grassmannian
          dimension := 2
          cartan_invariant := "twisted mode multiplication phase exp(i θ ω)"
          parity_invariant := "noncommutative 2-torus at θ ≠ 0"
          casimir_invariant := "tracial state on 𝕋²_θ"
          casimir_num := none
          casimir_den := none
          lean_owner := "InfoGeometry.SuperGrassmannian.QuantizedSuperGrassmannianSeamBridge" }
      , { id := "classical_torus"
          label := "Classical 𝕋²"
          carrier := .grassmannian
          dimension := 2
          cartan_invariant := "classical commutative 2-torus (θ → 0)"
          parity_invariant := "Fourier convolution algebra"
          casimir_invariant := "classical torus Poisson bracket"
          casimir_num := none
          casimir_den := none
          lean_owner := "InfoGeometry.SuperGrassmannian.QuantizedSuperGrassmannianSeamBridge" }
      , { id := "osp_seam_quantized"
          label := "OSp Seam"
          carrier := .grassmannian
          dimension := 8
          cartan_invariant := "3-layer quantized super-Grassmannian seam"
          parity_invariant := "even Nambu + boson Berezinian block"
          casimir_invariant := "Schur Berezinian & Moyal cocycle"
          casimir_num := none
          casimir_den := none
          lean_owner := "InfoGeometry.SuperGrassmannian.QuantizedSuperGrassmannianSeamBridge" }
      , { id := "classical_kks_gr"
          label := "Classical KKS"
          carrier := .grassmannian
          dimension := 8
          cartan_invariant := "classical coadjoint KKS symplectic manifold"
          parity_invariant := "even body reduction Berezinian"
          casimir_invariant := "Souriau KKS 2-form & Noether charges"
          casimir_num := none
          casimir_den := none
          lean_owner := "InfoGeometry.SuperGrassmannian.QuantizedSuperGrassmannianSeamBridge" }
      , { id := "osp_mat_ccr"
          label := "OSpMat Finite CCR"
          carrier := .grassmannian
          dimension := 4
          cartan_invariant := "finite-dimensional OSpMat(n|b) matrix algebra"
          parity_invariant := "supertrace STr([A, B])"
          casimir_invariant := "Tr([A, B]) = 0 vs Tr(ℏ I) ≠ 0"
          casimir_num := none
          casimir_den := none
          lean_owner := "InfoGeometry.SuperGrassmannian.QuantizedSuperGrassmannianSeamBridge" }
      ]
    edges :=
      [ { id := "inc_su2t_su4"
          source := "su2_isospin"
          target := "wigner_su4"
          kind := .inclusion
          functor_op := "Incl"
          description := "SU(2)_T ↪ SU(4) isospin subalgebra inclusion"
          lean_theorem := "InfoGeometry.Physics.Cl55WignerSU4Embedding.wigner_su4_casimir_and_lie_closure" }
      , { id := "inc_su2s_su4"
          source := "su2_spin"
          target := "wigner_su4"
          kind := .inclusion
          functor_op := "Incl"
          description := "SU(2)_S ↪ SU(4) spin subalgebra inclusion"
          lean_theorem := "InfoGeometry.Physics.Cl55WignerSU4Embedding.wigner_su4_casimir_and_lie_closure" }
      , { id := "inc_so13_so55"
          source := "so13_lorentz"
          target := "so55_lie"
          kind := .inclusion
          functor_op := "Incl"
          description := "SO(1,3) ↪ SO(5,5) Lorentz embedding in grade 0"
          lean_theorem := "InfoGeometry.Superalgebra.FiveGradedSuperalgebraFamilies.so55LorentzEmbed_commutator" }
      , { id := "inc_osp14_sl41"
          source := "osp14_super"
          target := "sl41_super"
          kind := .inclusion
          functor_op := "Incl"
          description := "OSp(1|4) ↪ SL(4|1) injective 5-graded superalgebra inclusion"
          lean_theorem := "InfoGeometry.Superalgebra.FiveGradedSuperalgebraFamilies.osp14ToSl41_injective" }
      , { id := "inc_su3_gl5c"
          source := "su3_color"
          target := "gl5c_levi"
          kind := .inclusion
          functor_op := "Incl"
          description := "SU(3)_c ↪ GL(5,ℂ) ⊂ SO(5,5)_ℂ color embedding in Witt Levi"
          lean_theorem := "InfoGeometry.Physics.Cl55WignerSU4Embedding.cl55_full_su3_gluon_neutrality_and_casimir" }
      , { id := "inc_gl5c_so55"
          source := "gl5c_levi"
          target := "so55_lie"
          kind := .inclusion
          functor_op := "Incl"
          description := "GL(5,ℂ) ⊂ SO(5,5)_ℂ Witt parabolic Levi inclusion"
          lean_theorem := "InfoGeometry.Orthogonal.O55ParaKahlerComplexSMBridge.complexifyGl5R" }
      , { id := "con_osp14_superpoincare"
          source := "osp14_super"
          target := "superpoincare"
          kind := .contraction
          functor_op := "Lim_c"
          description := "OSp(1|4) ⇝ SuperPoincaré Wigner–İnönü contraction"
          lean_theorem := "InfoGeometry.Categorical.Erlangen2FunctorOntology.contractionBracket_c_zero_abelian_p" }
      , { id := "con_so23_poincare"
          source := "so23_ads4"
          target := "poincare_13"
          kind := .contraction
          functor_op := "Lim_c"
          description := "SO(2,3) ⇝ Poincaré(1,3) cosmological-constant contraction"
          lean_theorem := "InfoGeometry.Categorical.Erlangen2FunctorOntology.contraction_pauliLubanski_casimir_link" }
      , { id := "tw_sl41_su221"
          source := "sl41_super"
          target := "su221_super"
          kind := .real_form_twist
          functor_op := "Twist_σ"
          description := "SL(4|1) ↔ SU(2,2|1) super-Hermitian real-form involution"
          lean_theorem := "InfoGeometry.Superalgebra.FiveGradedSuperalgebraFamilies.su221_complex_decomp" }
      , { id := "tw_parakahler_kahler"
          source := "parakahler_gr"
          target := "kahler_gr"
          kind := .real_form_twist
          functor_op := "Twist_σ"
          description := "ParaKähler (ε=+1) ↔ Kähler (ε=-1) Wick/Cartan twist"
          lean_theorem := "InfoGeometry.Categorical.Erlangen2FunctorOntology.twistUnifiedCartanComplex_preserves_theta" }
      , { id := "tw_so55_so10"
          source := "so55_lie"
          target := "so10_lie"
          kind := .real_form_twist
          functor_op := "Twist_σ"
          description := "SO(5,5) ↔ SO(10) split-vs-compact real form twist"
          lean_theorem := "InfoGeometry.Orthogonal.O55ParaKahlerComplexSMBridge.cartan_split_isCompl" }
      , { id := "dbl_o55_krein4n"
          source := "o55_group"
          target := "krein_4n"
          kind := .doubling
          functor_op := "D_Krein"
          description := "O(5,5) ↦ ℝ^{4N} (Krein doubled) forcing even signature (2p, 2q)"
          lean_theorem := "InfoGeometry.Krein.DoubleRealKreinGrading.doubled_signature_both_even" }
      , { id := "dbl_nambu_4n"
          source := "nambu_pn_2n"
          target := "nambu_4n"
          kind := .doubling
          functor_op := "D_Nambu"
          description := "Nambu (p,n) ↦ 4N×4N proton-neutron T=1/T=0 block doubling"
          lean_theorem := "InfoGeometry.Nuclear.IsospinNambuFourBlockDoubling.pnNambu4H_charge_conjugation" }
      , { id := "dbl_cl44_cl55"
          source := "cl44_cl11_tensor"
          target := "cl55_algebra"
          kind := .doubling
          functor_op := "D_Krein"
          description := "Cl(4,4) ⊗ Cl(1,1) ≃ Cl(5,5) Bott periodicity doubling"
          lean_theorem := "InfoGeometry.Krein.DoubleRealKreinGrading.clPQ_succ_succ_equiv_tensor" }
      , { id := "lim_weyl_poisson"
          source := "weyl_moyal_hbar"
          target := "poisson_4d"
          kind := .classical_limit
          functor_op := "ℏ→0"
          description := "Weyl-Moyal ⋆_ℏ ↦ Poisson 4D classical limit"
          lean_theorem := "InfoGeometry.SuperGrassmannian.QuantizedSuperGrassmannianSeamBridge.weylMoyal_classical_limit_and_first_order" }
      , { id := "lim_qtorus_torus"
          source := "quantum_torus_theta"
          target := "classical_torus"
          kind := .classical_limit
          functor_op := "θ→0"
          description := "Quantum Torus 𝕋²_θ ↦ Classical 𝕋² dequantization"
          lean_theorem := "InfoGeometry.SuperGrassmannian.QuantizedSuperGrassmannianSeamBridge.twistedModeMul_theta_zero" }
      , { id := "lim_osp_kks"
          source := "osp_seam_quantized"
          target := "classical_kks_gr"
          kind := .classical_limit
          functor_op := "ℏ,θ→0"
          description := "OSp Seam ↦ Classical KKS 3-layer seam reduction"
          lean_theorem := "InfoGeometry.SuperGrassmannian.QuantizedSuperGrassmannianSeamBridge.three_layer_classical_seam_reduction" }
      , { id := "nogo_o55_j"
          source := "o55_group"
          target := "krein_4n"
          kind := .no_go
          functor_op := "NoGo"
          description := "O(5,5) admits no orthogonal complex structure J, forcing Krein doubling"
          lean_theorem := "InfoGeometry.Orthogonal.O55SubgroupsAndComplexObstruction.no_orthogonal_complex_structure_55" }
      , { id := "nogo_ospmat_ccr"
          source := "osp_mat_ccr"
          target := "osp_seam_quantized"
          kind := .no_go
          functor_op := "NoGo"
          description := "Finite OSpMat CCR trace obstruction Tr([A,B])=0 ≠ Tr(ℏI)"
          lean_theorem := "InfoGeometry.SuperGrassmannian.QuantizedSuperGrassmannianSeamBridge.ospMat_ccr_trace_obstruction" }
      , { id := "nogo_pure_hfb"
          source := "pure_hfb_state"
          target := "drazin_core"
          kind := .no_go
          functor_op := "NoGo"
          description := "Pure-state spectral commutator [R, ∇S]=0 stalls entropy production"
          lean_theorem := "InfoGeometry.SuperGrassmannian.pure_hfb_commutator_entropy_obstruction" }
      ]
    generators :=
      [ { id := "gen_t3"
          symmetry_id := "su2_isospin"
          generator_name := "T_3"
          carrier := .fock
          cartan_weight := "(+1/2, -1/2) on (p, n)"
          parity := "even"
          casimir_contribution := "T_3^2 in T^2"
          breaking_term_id := some "mass_splitting_mn_mp"
          lean_decl := "InfoGeometry.Nuclear.ManyNucleonFockAlgebra.wignerSU4Isospin" }
      , { id := "gen_tau_pm"
          symmetry_id := "su2_isospin"
          generator_name := "T_±"
          carrier := .fock
          cartan_weight := "±1 isospin ladder"
          parity := "even"
          casimir_contribution := "1/2 (T_+ T_- + T_- T_+)"
          breaking_term_id := some "coulomb_vc"
          lean_decl := "InfoGeometry.Synthesis.ManyNucleonFockSymmetryBridge.fockIsospinSU2Gen" }
      , { id := "gen_su4_gt"
          symmetry_id := "wigner_su4"
          generator_name := "Y_{ij} (Gamow–Teller)"
          carrier := .fock
          cartan_weight := "(±1, ±1) spin-isospin root"
          parity := "even"
          casimir_contribution := "Y_{ij}^2 in C₂(SU(4))"
          breaking_term_id := some "coulomb_vc"
          lean_decl := "InfoGeometry.Synthesis.ManyNucleonFockSymmetryBridge.wignerSU4GamowTeller_mem_spinIsospinGenerators1" }
      , { id := "gen_cl55_so"
          symmetry_id := "so55_lie"
          generator_name := "B_{ab} = (1/4)[Γ_a, Γ_b]"
          carrier := .cl55
          cartan_weight := "so(5,5) root bivector"
          parity := "even (Cl²(5,5))"
          casimir_contribution := "B_{ab} B^{ab}"
          breaking_term_id := some "spin_orbit_vls"
          lean_decl := "InfoGeometry.Clifford.Cl55Matrix32SpinLieEquiv.bivectorLieEquivSpinSubalgebra" }
      , { id := "gen_su3_gluon"
          symmetry_id := "su3_color"
          generator_name := "T^a_{SU(3)} (color root)"
          carrier := .cl55
          cartan_weight := "SU(3)_c root in GL(5,ℂ)"
          parity := "even"
          casimir_contribution := "C₂(SU(3)_c) = 4/3"
          breaking_term_id := none
          lean_decl := "InfoGeometry.Physics.Cl55WignerSU4Embedding.colorRootGluon" }
      , { id := "gen_nambu_pair"
          symmetry_id := "nambu_4n"
          generator_name := "Δ_{T=1}, Δ_{T=0}"
          carrier := .r4n
          cartan_weight := "off-diagonal Nambu ±2"
          parity := "charge-conjugate odd"
          casimir_contribution := "pairing gap energy Δ²"
          breaking_term_id := some "pairing_t1_t0"
          lean_decl := "InfoGeometry.Nuclear.IsospinNambuFourBlockDoubling.pnNambu4H" }
      , { id := "gen_drazin_core_proj"
          symmetry_id := "drazin_core"
          generator_name := "P_core = M M^D"
          carrier := .r4n
          cartan_weight := "0 (Cartan-commuting)"
          parity := "even idempotent"
          casimir_contribution := "core rank projector"
          breaking_term_id := some "drazin_q_rad"
          lean_decl := "InfoGeometry.Synthesis.DrazinCoreCartanNoetherBridge.coreD" }
      , { id := "gen_pauli_occ"
          symmetry_id := "pauli_fock_vac"
          generator_name := "R_p (occupied proton projector)"
          carrier := .fock
          cartan_weight := "0 (Pauli projector)"
          parity := "even idempotent"
          casimir_contribution := "Pauli blocking factor (1 - R_p)"
          breaking_term_id := some "pauli_blocking_1_rp"
          lean_decl := "InfoGeometry.Nuclear.ManyNucleonFockAlgebra.protonProj1" }
      , { id := "gen_sl41_z"
          symmetry_id := "sl41_super"
          generator_name := "Z_grade"
          carrier := .grassmannian
          cartan_weight := "5-grading Cartan element"
          parity := "even (grade 0)"
          casimir_contribution := "STr(Z_grade^2) = 4"
          breaking_term_id := none
          lean_decl := "InfoGeometry.Superalgebra.FiveGradedSuperalgebraFamilies.sl41Z_grade" }
      , { id := "gen_osp14_q"
          symmetry_id := "osp14_super"
          generator_name := "Q_α (OSp supercharge)"
          carrier := .grassmannian
          cartan_weight := "+1 grade odd"
          parity := "odd (Γ₅ Q Γ₅ = -Q)"
          casimir_contribution := "{Q, Q} ∈ g₊₂"
          breaking_term_id := none
          lean_decl := "InfoGeometry.Superalgebra.FiveGradedSuperalgebraFamilies.osp14Q" }
      , { id := "gen_superpoincare_p"
          symmetry_id := "superpoincare"
          generator_name := "P_μ (translation)"
          carrier := .grassmannian
          cartan_weight := "+2 nilpotent ideal"
          parity := "even (grade +2)"
          casimir_contribution := "P² = M² (STr(P_μ P_ν) = 0)"
          breaking_term_id := none
          lean_decl := "InfoGeometry.Superalgebra.FiveGradedSuperalgebraFamilies.sl41P" }
      ]
    breaking_terms :=
      [ { id := "mass_splitting_mn_mp"
          symbol := "m_n - m_p"
          broken_symmetry := "su2_isospin"
          preserved_subgroup := "u1_t3"
          target_carrier := .fock
          lean_theorem := "InfoGeometry.Synthesis.ManyNucleonFockSymmetryBridge.isospin_broken_of_mass_ne" }
      , { id := "coulomb_vc"
          symbol := "V_C"
          broken_symmetry := "wigner_su4"
          preserved_subgroup := "u1_z_u1_n"
          target_carrier := .fock
          lean_theorem := "InfoGeometry.Nuclear.IsobaricMultipletIMMEAndGarveyKelson.coulombDisplacementEnergy_pos" }
      , { id := "spin_orbit_vls"
          symbol := "V_{ls}"
          broken_symmetry := "wigner_su4"
          preserved_subgroup := "su2_isospin"
          target_carrier := .cl55
          lean_theorem := "InfoGeometry.Physics.Cl55WignerSU4Embedding.collective_spin_orbit_preserves_isospin_breaks_su4" }
      , { id := "pairing_t1_t0"
          symbol := "Δ_{T=1}/Δ_{T=0}"
          broken_symmetry := "u1_n"
          preserved_subgroup := "nambu_z2"
          target_carrier := .r4n
          lean_theorem := "InfoGeometry.Nuclear.IsospinNambuFourBlockDoubling.pnNambu4H" }
      , { id := "drazin_q_rad"
          symbol := "Q_rad"
          broken_symmetry := "nambu_4n"
          preserved_subgroup := "drazin_core"
          target_carrier := .r4n
          lean_theorem := "InfoGeometry.Synthesis.DrazinCoreCartanNoetherBridge.coreD_zero_leakage" }
      , { id := "pauli_blocking_1_rp"
          symbol := "1 - R_p"
          broken_symmetry := "u1_n"
          preserved_subgroup := "pauli_fock_vac"
          target_carrier := .fock
          lean_theorem := "InfoGeometry.Nuclear.NeutronStabilizationPauliCartanBridge.pauli_blocking_annihilates" }
      ]
  }

-- ============================================================================
-- Section 3: Kernel-Checked Consistency Theorems & Anchor Witnesses
-- ============================================================================

def NuclearPhylogenyTable.nodeIds (t : NuclearPhylogenyTable) : List String :=
  t.nodes.map (·.id)

def NuclearPhylogenyTable.breakingTermIds (t : NuclearPhylogenyTable) : List String :=
  t.breaking_terms.map (·.id)

def NuclearPhylogenyTable.findNode? (t : NuclearPhylogenyTable) (nid : String) : Option SymmetryNode :=
  t.nodes.find? (·.id == nid)

/-- Every phylogeny edge has both `source` and `target` in `nuclearPhylogenyMatrix.nodeIds`. -/
theorem nuclearPhylogenyMatrix_edges_endpoints_valid :
    ∀ e ∈ nuclearPhylogenyMatrix.edges,
      e.source ∈ nuclearPhylogenyMatrix.nodeIds ∧
      e.target ∈ nuclearPhylogenyMatrix.nodeIds := by
  decide

/-- All 4 algebraic carriers (`Cl(5,5)`, `ℝ^{4N}`, `Λ• H₁`, `Gr(p|q)`) are covered by nodes. -/
theorem nuclearPhylogenyMatrix_all_carriers_covered :
    ∀ c : CarrierKind,
      ∃ n ∈ nuclearPhylogenyMatrix.nodes, n.carrier = c := by
  intro c
  cases c with
  | cl55 => decide
  | r4n => decide
  | fock => decide
  | grassmannian => decide

/-- All 6 phylogeny edge kinds are covered by edges in `nuclearPhylogenyMatrix`. -/
theorem nuclearPhylogenyMatrix_all_edge_kinds_covered :
    ∀ k : EdgeKind,
      ∃ e ∈ nuclearPhylogenyMatrix.edges, e.kind = k := by
  intro k
  cases k with
  | inclusion => decide
  | contraction => decide
  | real_form_twist => decide
  | doubling => decide
  | classical_limit => decide
  | no_go => decide

/-- Every generator references a valid symmetry node, a valid breaking term (when present),
    and strictly agrees with its referenced node's carrier. -/
theorem nuclearPhylogenyMatrix_generators_valid :
    ∀ g ∈ nuclearPhylogenyMatrix.generators,
      g.symmetry_id ∈ nuclearPhylogenyMatrix.nodeIds ∧
      (∀ bid : String, g.breaking_term_id = some bid →
        bid ∈ nuclearPhylogenyMatrix.breakingTermIds) ∧
      (∃ n ∈ nuclearPhylogenyMatrix.nodes, n.id = g.symmetry_id ∧ n.carrier = g.carrier) := by
  decide

/-- Every symmetry-breaking term references valid broken/preserved nodes, has non-empty
    symbol/carrier metadata, and all 6 mandatory nuclear breaking terms are present. -/
theorem nuclearPhylogenyMatrix_breaking_terms_valid :
    (∀ b ∈ nuclearPhylogenyMatrix.breaking_terms,
      b.broken_symmetry ∈ nuclearPhylogenyMatrix.nodeIds ∧
      b.preserved_subgroup ∈ nuclearPhylogenyMatrix.nodeIds ∧
      b.symbol ≠ "" ∧
      b.lean_theorem ≠ "") ∧
    (∀ sym ∈ ["m_n - m_p", "V_C", "V_{ls}", "Δ_{T=1}/Δ_{T=0}", "Q_rad", "1 - R_p"],
      ∃ b ∈ nuclearPhylogenyMatrix.breaking_terms, b.symbol = sym) := by
  decide

/-- Exact Lean `ToJson` / `FromJson` round-trip check for `CarrierKind` and `EdgeKind`. -/
theorem carrierKind_edgeKind_json_roundtrip :
    (∀ c : CarrierKind, FromJson.fromJson? (toJson c) = Except.ok c) ∧
    (∀ k : EdgeKind, FromJson.fromJson? (toJson k) = Except.ok k) := by
  refine ⟨fun c => ?_, fun k => ?_⟩
  · cases c <;> rfl
  · cases k <;> rfl

/-- Direct kernel witness tying the phylogeny table entries to the real owner Lean theorems. -/
theorem nuclearPhylogenyMatrix_anchor_theorems_witness :
    (¬ ∃ J : InfoGeometry.Clifford.O55SymmetricBlockGrading.Mat55,
      Matrix.transpose J * InfoGeometry.Clifford.O55SymmetricBlockGrading.splitMetric * J =
        InfoGeometry.Clifford.O55SymmetricBlockGrading.splitMetric ∧ J * J = -1) ∧
    (∀ k : ℤ,
      InfoGeometry.Canonical.MoyalQuantumTorus.quantumTorusPhase 0 = 1 ∧
      InfoGeometry.Canonical.MoyalQuantumTorus.quantumTorusPhase (k : ℝ) = 1) ∧
    (∀ x y : ℂ × InfoGeometry.Canonical.MoyalQuantumTorus.FourierMode,
      InfoGeometry.SuperGrassmannian.QuantizedSuperGrassmannianSeamBridge.twistedModeMul 0 x y =
        (x.1 * y.1, InfoGeometry.Canonical.MoyalQuantumTorus.addMode x.2 y.2)) ∧
    (∀ {mp mn : ℝ}, mp ≠ mn →
      InfoGeometry.Synthesis.ManyNucleonFockSymmetryBridge.isospinMassDiag mp mn *
        InfoGeometry.Synthesis.ManyNucleonFockSymmetryBridge.isospinTau1 ≠
      InfoGeometry.Synthesis.ManyNucleonFockSymmetryBridge.isospinTau1 *
        InfoGeometry.Synthesis.ManyNucleonFockSymmetryBridge.isospinMassDiag mp mn) ∧
    (∀ {e2 R Z : ℝ}, 0 < e2 → 0 < R → (1 / 2 : ℝ) < Z →
      0 < InfoGeometry.Nuclear.IsobaricMultipletIMMEAndGarveyKelson.coulombDisplacementEnergy e2 R Z) ∧
    (∀ (A : ℕ), 0 < A → ∀ (j : Fin 3),
      InfoGeometry.Physics.Cl55WignerSU4Embedding.collectiveLS A *
          InfoGeometry.Physics.Cl55WignerSU4Embedding.collectiveT A j -
        InfoGeometry.Physics.Cl55WignerSU4Embedding.collectiveT A j *
          InfoGeometry.Physics.Cl55WignerSU4Embedding.collectiveLS A = 0) ∧
    (∀ (p q : ℕ), Even (2 * p) ∧ Even (2 * q)) ∧
    Function.Injective
      InfoGeometry.Superalgebra.FiveGradedSuperalgebraFamilies.superPoincareToSl41.toNonUnitalAlgHom ∧
    Function.Injective
      InfoGeometry.Superalgebra.FiveGradedSuperalgebraFamilies.osp14ToSl41.toNonUnitalAlgHom ∧
    (∀ (n : ℕ) (K X Y : Matrix (Fin n) (Fin n) ℝ),
      InfoGeometry.Quantization.ParaKahlerSuperGrassmannianKilling.cyclicTraceBilin n
          (InfoGeometry.Quantization.ParaKahlerSuperGrassmannianKilling.lie K X) Y +
        InfoGeometry.Quantization.ParaKahlerSuperGrassmannianKilling.cyclicTraceBilin n
          X (InfoGeometry.Quantization.ParaKahlerSuperGrassmannianKilling.lie K Y) = 0) ∧
    (∀ {A : Type} [Ring A] {M MD : A} {k : ℕ},
      InfoGeometry.Canonical.Drazin.IsDrazinInverse M MD k → ∀ X : A,
        InfoGeometry.Canonical.Drazin.IsDrazinInverse.complementaryProjection M MD *
            InfoGeometry.Synthesis.DrazinCoreCartanNoetherBridge.coreD M MD X = 0 ∧
          InfoGeometry.Synthesis.DrazinCoreCartanNoetherBridge.coreD M MD X *
            InfoGeometry.Canonical.Drazin.IsDrazinInverse.complementaryProjection M MD = 0) ∧
    (∀ {A : Type} [Ring A] {R_p R_n O_beta : A},
      R_p * R_p = R_p → R_p * O_beta = O_beta → (1 - R_p) * O_beta * R_n = 0) ∧
    (∀ {n : ℕ} {R gradS : InfoGeometry.SuperGrassmannian.NambuMat n},
      R * gradS = gradS * R → R * (R * gradS - gradS * R) - (R * gradS - gradS * R) * R = 0) ∧
    (∀ {n b : ℕ}, 0 < n + b → ∀ {ℏ : ℝ}, ℏ ≠ 0 →
      ∀ (A B : InfoGeometry.SuperGrassmannian.OrthosymplecticSupermatrixBerezinian.OSpMat n b ℝ),
        (A * B - B * A).trace = 0 ∧
        (ℏ • (1 : InfoGeometry.SuperGrassmannian.OrthosymplecticSupermatrixBerezinian.OSpMat n b ℝ)).trace =
          ℏ * (2 * (n : ℝ) + 2 * (b : ℝ)) ∧
        A * B - B * A ≠
          ℏ • (1 : InfoGeometry.SuperGrassmannian.OrthosymplecticSupermatrixBerezinian.OSpMat n b ℝ)) ∧
    (∀ {A : Type} [Ring A] [Algebra ℝ A]
      (C : InfoGeometry.Quantization.ParaKahlerSuperGrassmannianKilling.CartanInvolution A) (X Y : A),
      InfoGeometry.Categorical.Erlangen2FunctorOntology.contractionBracket C 0 (C.projP X) (C.projP Y) = 0 ∧
      InfoGeometry.Categorical.Erlangen2FunctorOntology.contractionBracket C 0 (C.projK X) (C.projP Y) =
        InfoGeometry.Quantization.ParaKahlerSuperGrassmannianKilling.lie (C.projK X) (C.projP Y)) ∧
    (∀ (n : ℕ)
      (U : InfoGeometry.Quantization.ParaKahlerSuperGrassmannianKilling.UnifiedCartanStructure
        (Matrix (Fin n) (Fin n) ℂ))
      (X : Matrix (Fin n) (Fin n) ℂ),
      (InfoGeometry.Categorical.Erlangen2FunctorOntology.twistUnifiedCartanComplex U).ε = -U.ε ∧
      (InfoGeometry.Categorical.Erlangen2FunctorOntology.twistUnifiedCartanComplex U).theta X =
        U.theta X) ∧
    (∀ (c s : ℝ), c ^ 2 - s ^ 2 = 1 → ∀ (J K : Fin 3 → ℝ) (P : Fin 4 → ℝ),
      let P' := InfoGeometry.Synthesis.ErlangenNuclearSpacetimeBridge.boostZVec c s P
      let W' := InfoGeometry.Synthesis.ErlangenNuclearSpacetimeBridge.pauliLubanski
        (InfoGeometry.Synthesis.ErlangenNuclearSpacetimeBridge.boostZJ c s J K)
        (InfoGeometry.Synthesis.ErlangenNuclearSpacetimeBridge.boostZK c s J K) P'
      InfoGeometry.Synthesis.ErlangenNuclearSpacetimeBridge.minkDot P' P' =
        InfoGeometry.Synthesis.ErlangenNuclearSpacetimeBridge.minkDot P P ∧
      InfoGeometry.Synthesis.ErlangenNuclearSpacetimeBridge.minkDot W' W' =
        InfoGeometry.Synthesis.ErlangenNuclearSpacetimeBridge.minkDot
          (InfoGeometry.Synthesis.ErlangenNuclearSpacetimeBridge.pauliLubanski J K P)
          (InfoGeometry.Synthesis.ErlangenNuclearSpacetimeBridge.pauliLubanski J K P) ∧
      InfoGeometry.Synthesis.ErlangenNuclearSpacetimeBridge.minkDot
        (InfoGeometry.Synthesis.ErlangenNuclearSpacetimeBridge.pauliLubanski J K P) P = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact InfoGeometry.Orthogonal.O55SubgroupsAndComplexObstruction.no_orthogonal_complex_structure_55
  · exact InfoGeometry.SuperGrassmannian.QuantizedSuperGrassmannianSeamBridge.quantumTorusPhase_classical_limit
  · exact InfoGeometry.SuperGrassmannian.QuantizedSuperGrassmannianSeamBridge.twistedModeMul_theta_zero
  · intro mp mn hne
    exact InfoGeometry.Synthesis.ManyNucleonFockSymmetryBridge.isospin_broken_of_mass_ne hne
  · intro e2 R Z he2 hR hZ
    exact InfoGeometry.Nuclear.IsobaricMultipletIMMEAndGarveyKelson.coulombDisplacementEnergy_pos he2 hR hZ
  · intro A hA j
    exact (InfoGeometry.Physics.Cl55WignerSU4Embedding.collective_spin_orbit_preserves_isospin_breaks_su4 A hA 0 j).1
  · exact InfoGeometry.Krein.DoubleRealKreinGrading.doubled_signature_both_even
  · exact InfoGeometry.Superalgebra.FiveGradedSuperalgebraFamilies.superPoincareToSl41_injective
  · exact InfoGeometry.Superalgebra.FiveGradedSuperalgebraFamilies.osp14ToSl41_injective
  · exact InfoGeometry.Quantization.ParaKahlerSuperGrassmannianKilling.cyclic_trace_ad_unconditionally_skew
  · intro A _ M MD k hD X
    exact InfoGeometry.Synthesis.DrazinCoreCartanNoetherBridge.coreD_zero_leakage hD X
  · intro A _ R_p R_n O_beta hRp hocc
    exact InfoGeometry.Nuclear.NeutronStabilizationPauliCartanBridge.pauli_blocking_annihilates hRp hocc
  · intro n R gradS hcomm
    exact InfoGeometry.SuperGrassmannian.pure_hfb_commutator_entropy_obstruction hcomm
  · intro n b hnb ℏ hℏ A B
    exact InfoGeometry.SuperGrassmannian.QuantizedSuperGrassmannianSeamBridge.ospMat_ccr_trace_obstruction hnb hℏ A B
  · intro A _ _ C X Y
    exact InfoGeometry.Categorical.Erlangen2FunctorOntology.contractionBracket_c_zero_abelian_p C X Y
  · intro n U X
    exact ⟨rfl, InfoGeometry.Categorical.Erlangen2FunctorOntology.twistUnifiedCartanComplex_preserves_theta U X⟩
  · intro c s hcs J K P
    exact InfoGeometry.Categorical.Erlangen2FunctorOntology.contraction_pauliLubanski_casimir_link c s hcs J K P

#print axioms nuclearPhylogenyMatrix_edges_endpoints_valid
#print axioms nuclearPhylogenyMatrix_all_carriers_covered
#print axioms nuclearPhylogenyMatrix_all_edge_kinds_covered
#print axioms nuclearPhylogenyMatrix_generators_valid
#print axioms nuclearPhylogenyMatrix_breaking_terms_valid
#print axioms carrierKind_edgeKind_json_roundtrip
#print axioms nuclearPhylogenyMatrix_anchor_theorems_witness

end InfoGeometry.Synthesis.NuclearPhylogenyMatrix
