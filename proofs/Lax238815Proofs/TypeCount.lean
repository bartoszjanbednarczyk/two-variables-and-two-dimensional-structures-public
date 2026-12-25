import Lax238815.TypeCount
import Lax238815Proofs.FormulaFacts

set_option linter.unusedVariables.analyzeTactics true

/-!
# The number of types of a sentence in Scott normal form

For a sentence `φ` in Scott normal form, the sets `α_φ` of `1`-types and `β_φ` of `2`-types
over the signature of `φ` are finite, and each has at most `2 ^ (c * |φ|)` elements, where
the constant `c` depends only on the finite set `O` of distinguished symbols. The paper
states this as an observation, without a proof.
-/

namespace Lax238815Proofs

open Lax238815.Syntax Lax238815.Types Lax238815.ScottNormalForm

namespace TypeCount

variable {ν κ : Type}

open Lax238815Proofs.FormulaFacts (atomList mem_atomList)

/-- The equalities between variables. -/
def eqAtoms : List (Atom ν κ) :=
  [.eq (.var .x) (.var .x), .eq (.var .x) (.var .y), .eq (.var .y) (.var .x),
    .eq (.var .y) (.var .y)]

/-- The atoms of a distinguished symbol applied to variables. -/
def ordAtoms (o : OrdSym) : List (Atom ν κ) :=
  [.ord o (.var .x) (.var .x), .ord o (.var .x) (.var .y), .ord o (.var .y) (.var .x),
    .ord o (.var .y) (.var .y)]

/-- The atoms of the predicate name of an atom, applied to one or two variables. -/
def variants : Atom ν κ → List (Atom ν κ)
  | .rel P _ =>
    [.rel P [.var .x], .rel P [.var .y], .rel P [.var .x, .var .x], .rel P [.var .x, .var .y],
      .rel P [.var .y, .var .x], .rel P [.var .y, .var .y]]
  | _ => []

/-- An atom has at most six variants. -/
theorem length_variants_le (a : Atom ν κ) : (variants a).length ≤ 6 := by
  cases a <;> simp [variants]

/-- A list that contains every atom over the signature of a sentence without constants whose
predicates have arity `1` or `2`, when `L` lists the distinguished symbols. -/
def candidates (L : List OrdSym) (φ : Formula ν κ) : List (Atom ν κ) :=
  eqAtoms ++ (L.flatMap ordAtoms ++ (atomList φ).flatMap variants)

/-- The candidate list has at most `4 + 4|L| + 6|φ|` atoms. -/
theorem length_candidates (L : List OrdSym) (φ : Formula ν κ) :
    (candidates L φ).length ≤ 4 + 4 * L.length + 6 * φ.size := by
  have h₁ := FormulaFacts.length_flatMap_le (ordAtoms (ν := ν) (κ := κ)) L 4
    (fun _ _ => by simp [ordAtoms])
  have h₂ := FormulaFacts.length_flatMap_le variants (atomList φ) 6
    (fun a _ => length_variants_le (ν := ν) (κ := κ) a)
  have h₃ := FormulaFacts.length_atomList φ
  simp only [candidates, List.length_append]
  have h₄ : (eqAtoms (ν := ν) (κ := κ)).length = 4 := rfl
  omega

/-- A term without constants is one of the two variables. -/
theorem term_eq_var (t : Term κ) (ht : t.consts = ∅) : t = .var .x ∨ t = .var .y := by
  cases t with
  | var v => cases v <;> simp
  | const c => simp [Term.consts] at ht

/-- Every atom over the signature of a sentence without constants whose predicates have arity
`1` or `2` is in the list of candidates, when `L` contains `O`. -/
theorem mem_candidates (O : Set OrdSym) (L : List OrdSym) (hL : ∀ o ∈ O, o ∈ L)
    (φ : Formula ν κ) (hφ : φ.UnaryBinary) (V : Set Var) (a : Atom ν κ)
    (ha : a ∈ sigAtoms O φ V) : a ∈ candidates L φ := by
  obtain ⟨hsym, hconsts, -⟩ := ha
  rw [hφ.1] at hconsts
  have hterm : ∀ t ∈ a.terms, t = .var .x ∨ t = .var .y := by
    intro t ht
    apply term_eq_var
    ext c
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hc
    exact hconsts ⟨t, ht, hc⟩
  cases a with
  | eq s t =>
    have hs := hterm s (by simp [Atom.terms])
    have ht := hterm t (by simp [Atom.terms])
    rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> simp [candidates, eqAtoms]
  | ord o s t =>
    have hs := hterm s (by simp [Atom.terms])
    have ht := hterm t (by simp [Atom.terms])
    have ho : o ∈ L := hL o hsym
    simp only [candidates, List.mem_append, List.mem_flatMap]
    refine Or.inr (Or.inl ⟨o, ho, ?_⟩)
    rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> simp [ordAtoms]
  | rel P ts =>
    obtain ⟨ts', hmem, hlen⟩ := hsym
    have har := hφ.2 _ ⟨ts', hmem, hlen⟩
    simp only [candidates, List.mem_append, List.mem_flatMap]
    refine Or.inr (Or.inr ⟨.rel P ts', (mem_atomList φ _).2 hmem, ?_⟩)
    simp only [Atom.terms] at hterm
    rcases har with har | har
    · obtain ⟨t, rfl⟩ := List.length_eq_one_iff.1 har
      rcases hterm t (by simp) with rfl | rfl <;> simp [variants]
    · obtain ⟨s, t, rfl⟩ := List.length_eq_two.1 har
      rcases hterm s (by simp) with rfl | rfl <;> rcases hterm t (by simp) with rfl | rfl <;>
        simp [variants]

/-- A set of subsets of the members of a list `l` is finite, with at most `2 ^ l.length`
elements. -/
theorem ncard_le_of_subset_list {α : Type} (l : List α) (T : Set (Set α))
    (hT : ∀ τ ∈ T, ∀ a ∈ τ, a ∈ l) : T.Finite ∧ T.ncard ≤ 2 ^ l.length := by
  classical
  have hfin : ({a | a ∈ l} : Set α).Finite := l.finite_toSet
  have hsub : T ⊆ 𝒫 {a | a ∈ l} := fun τ hτ a ha => hT τ hτ a ha
  have hcard : ({a | a ∈ l} : Set α).ncard ≤ l.length := by
    have : ({a | a ∈ l} : Set α) = ↑l.toFinset := by ext a; simp
    rw [this, Set.ncard_coe_finset]
    exact l.toFinset_card_le
  refine ⟨hfin.powerset.subset hsub, ?_⟩
  calc T.ncard ≤ (𝒫 {a | a ∈ l}).ncard := Set.ncard_le_ncard hsub hfin.powerset
    _ = 2 ^ ({a | a ∈ l} : Set α).ncard := Set.ncard_powerset _ hfin
    _ ≤ 2 ^ l.length := Nat.pow_le_pow_right Nat.two_pos hcard

end TypeCount

/-- The sets of `1`-types and of `2`-types of a sentence in Scott normal form are finite, with
at most `2 ^ (c * |φ|)` elements each, for a constant `c` that depends only on `O`.

Paper: "For~$\varphi$ in Scott normal form, their sizes are exponential in~$|\varphi|$."
Paper uses: none -/
theorem TypeCount.step1 (O : Set OrdSym) (hO : O.Finite) :
    ∃ c : ℕ, ∀ {ν κ : Type} (φ : Formula ν κ), InNormalForm O φ →
      (oneTypes O φ).Finite ∧ (oneTypes O φ).ncard ≤ 2 ^ (c * φ.size) ∧
      (twoTypes O φ).Finite ∧ (twoTypes O φ).ncard ≤ 2 ^ (c * φ.size) := by
  classical
  refine ⟨4 * hO.toFinset.card + 10, ?_⟩
  intro ν κ φ hφ
  obtain ⟨m, χ, χs, ⟨-, -, -, hUB⟩, hφ⟩ := hφ
  rw [← hφ] at hUB
  have hL : ∀ o ∈ O, o ∈ hO.toFinset.toList := fun o ho => by
    simpa using ho
  have hlen := TypeCount.length_candidates hO.toFinset.toList φ
  have hsize := FormulaFacts.one_le_size φ
  have hbound : (TypeCount.candidates hO.toFinset.toList φ).length ≤
      (4 * hO.toFinset.card + 10) * φ.size := by
    rw [Finset.length_toList] at hlen
    have hmul : 4 * hO.toFinset.card ≤ 4 * hO.toFinset.card * φ.size :=
      Nat.le_mul_of_pos_right _ hsize
    calc (TypeCount.candidates hO.toFinset.toList φ).length
        ≤ 4 + 4 * hO.toFinset.card + 6 * φ.size := hlen
      _ ≤ 4 * hO.toFinset.card * φ.size + 10 * φ.size := by omega
      _ = (4 * hO.toFinset.card + 10) * φ.size := (Nat.add_mul _ _ _).symm
  have hpow : 2 ^ (TypeCount.candidates hO.toFinset.toList φ).length ≤
      2 ^ ((4 * hO.toFinset.card + 10) * φ.size) := Nat.pow_le_pow_right Nat.two_pos hbound
  have h1 := TypeCount.ncard_le_of_subset_list (TypeCount.candidates hO.toFinset.toList φ)
    (oneTypes O φ) (by
      rintro τ ⟨A, -, -, 𝔄, a, -, rfl⟩ α hα
      exact TypeCount.mem_candidates O _ hL φ hUB _ α hα.1)
  have h2 := TypeCount.ncard_le_of_subset_list (TypeCount.candidates hO.toFinset.toList φ)
    (twoTypes O φ) (by
      rintro τ ⟨A, -, -, 𝔄, a, b, -, -, rfl⟩ α hα
      exact TypeCount.mem_candidates O _ hL φ hUB _ α hα.1)
  exact ⟨h1.1, h1.2.trans hpow, h2.1, h2.2.trans hpow⟩

/--
---
conclusion: Lax238815.TypeCount.type_count
---
The paper states the bound without a proof: it is one sentence of the paragraph that defines
the types.
-/
theorem TypeCount (O : Set OrdSym) (hO : O.Finite) :
    ∃ c : ℕ, ∀ {ν κ : Type} (φ : Formula ν κ), InNormalForm O φ →
      (oneTypes O φ).Finite ∧ (oneTypes O φ).ncard ≤ 2 ^ (c * φ.size) ∧
      (twoTypes O φ).Finite ∧ (twoTypes O φ).ncard ≤ 2 ^ (c * φ.size) := by
  -- paper: "For φ in Scott normal form, their sizes are exponential in |φ|."
  have h := Lax238815Proofs.TypeCount.step1 O hO
  exact h

end Lax238815Proofs
