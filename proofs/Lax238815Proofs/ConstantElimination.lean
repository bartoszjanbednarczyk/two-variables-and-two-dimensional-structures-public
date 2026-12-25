import Mathlib.Tactic
import Lax238815.ConstantElimination
import Lax238815Proofs.FormulaFacts

set_option linter.unusedVariables.analyzeTactics true

/-!
# Eliminating constants

Step 3 of the reduction to Scott normal form (Appendix A). The paper gives no argument of its
own for the fact that every predicate now has arity `1` or `2`, derives from it that an atom
with a constant lacks a variable, citing [Pratt-Hartmann 2023, Lem. 3.6], and states without
proof that the constants can be read off from the predicates `P_c` in every model of the
added conjuncts. Faithfulness rests on reading off the constants: a model of the input is
expanded so that every `P_c` holds for `c` only, a model of the output gives the constants
back, and in both cases every replaced atom keeps its truth value.

It is also proved here that the replacements can be made until no atom contains a constant.
This is not a sentence of the paper: the sentence "As long as some atom γ contains a constant
c, we replace γ by ∃u (P_c(u) ∧ γ') …" takes it for granted. The reason for it is, on this
reading, the first sentence of Step 3: an atom with a constant lacks a variable. Not in the
paper: the replacements of one atom come to a stop, as each leaves fewer occurrences of
constants in the atom, and an induction on subformulas carries them from the atoms to the
whole formula.
-/

namespace Lax238815Proofs

open Lax238815.Syntax Lax238815.Semantics Lax238815.OrderedStructures
open Lax238815.FaithfulSteps Lax238815.EqualConstants Lax238815.ConstantElimination

variable {ν κ : Type}

/-- The fresh predicates are interpreted as intended: `𝔅` interprets the old predicates and
the distinguished symbols as `𝔄` does, and for every constant `c` of `φ` the predicate `P_c`
holds for `c` only, that is, exactly for the element that `c` denotes in `𝔄`. -/
def ConstantElimination.Intended {A : Type} (φ : Formula ν κ) (𝔄 : Struct ν κ A)
    (𝔅 : Struct (ν ⊕ κ) κ A) : Prop :=
  (∀ P : ν, 𝔅.rel (Sum.inl P) = 𝔄.rel P) ∧ 𝔅.ord = 𝔄.ord ∧
    ∀ c ∈ φ.consts, ∀ a : A, 𝔅.rel (Sum.inr c) [a] ↔ a = 𝔄.const c

/-- The expansion of `𝔄` by the fresh predicates: `P_c` holds for the element that `c`
denotes and for nothing else; the old symbols are kept. -/
def ConstantElimination.expand {A : Type} (𝔄 : Struct ν κ A) : Struct (ν ⊕ κ) κ A :=
  { rel := Sum.elim 𝔄.rel (fun c l => l = [𝔄.const c])
    const := 𝔄.const
    ord := 𝔄.ord }

/-- An atom of `φ̂` with a predicate has one or two arguments. -/
theorem ConstantElimination.hat_atoms (φ : Formula ν κ) :
    ∀ a ∈ (Lax238815.ArityReduction.hat φ).atoms, ∀ P ts, a = Atom.rel P ts →
      ts.length = 1 ∨ ts.length = 2 := by
  rintro a ha P ts rfl
  obtain ⟨b, -, hb⟩ := (FormulaFacts.mem_atoms_hat φ _).1 ha
  rcases FormulaFacts.atoms_hatAtom b _ hb with ⟨_, _, _, h⟩ | ⟨_, _, _, _, h⟩ |
    ⟨_, _, _, hts, h⟩ | ⟨_, _, _, _, h⟩
  · cases h
  · cases h
  · cases h
    omega
  · cases h
    exact Or.inr rfl

/-- Paper: "Now every predicate has arity 1 or 2,"
Paper uses: none -/
theorem ConstantElimination.step1 (φ : Formula ν κ) :
    (∀ p ∈ (Lax238815.ArityReduction.hat φ).preds, p.2 = 1 ∨ p.2 = 2) ∧
      ∀ (γ : Atom ν κ) (ρ : Var → Term κ),
        ∀ p ∈ (Lax238815.ArityReduction.heart γ ρ).preds, p.2 = 1 ∨ p.2 = 2 := by
  constructor
  · rintro ⟨P, n⟩ ⟨ts, hts, hlen⟩
    have h := ConstantElimination.hat_atoms φ _ hts P ts rfl
    have hlen' : ts.length = n := hlen
    rw [hlen'] at h
    exact h
  · rintro γ ρ ⟨P, n⟩ ⟨ts, hts, hlen⟩
    have hlen' : ts.length = n := hlen
    have hts' : Atom.rel P ts ∈
        (({Atom.rel (Sum.inr (Lax238815.ArityReduction.substAtom ρ γ)) [Term.x, Term.y]} ∪
            {Atom.rel (Sum.inr γ) [ρ Var.x, ρ Var.y]}) ∪
          ({Atom.rel (Sum.inr γ) [ρ Var.x, ρ Var.y]} ∪
            {Atom.rel (Sum.inr (Lax238815.ArityReduction.substAtom ρ γ)) [Term.x, Term.y]}) :
          Set (Atom (ν ⊕ Atom ν κ) κ)) := hts
    right
    rcases hts' with (h | h) | (h | h)
    all_goals
      cases h
      exact hlen'.symm

/--
---
conclusion: Lax238815.ConstantElimination.now_arity
---
The paper gives no argument of its own for this clause; the sentence that it opens ends with
the citation [Pratt-Hartmann 2023, Lem. 3.6].
The evident argument: in the atoms of `φ̂` and of the sentences `(♥)`, a fresh predicate is
applied to two terms, and an old predicate is kept only where it is applied to one or two terms.
-/
theorem ConstantElimination.now_arity (φ : Formula ν κ) :
    (∀ p ∈ (Lax238815.ArityReduction.hat φ).preds, p.2 = 1 ∨ p.2 = 2) ∧
      ∀ (γ : Atom ν κ) (ρ : Var → Term κ),
        ∀ p ∈ (Lax238815.ArityReduction.heart γ ρ).preds, p.2 = 1 ∨ p.2 = 2 := by
  -- paper: "Now every predicate has arity 1 or 2,"
  exact Lax238815Proofs.ConstantElimination.step1 φ

/-- A list of at most two terms that contains a constant lacks one of the variables. -/
theorem ConstantElimination.short_list_lacks (l : List (Term κ)) (hl : l.length ≤ 2) (c : κ)
    (hc : Term.const c ∈ l) : ∃ u : Var, ∀ t ∈ l, u ∉ t.vars := by
  match l, hl, hc with
  | [a], _, hc =>
    have ha : a = Term.const c := (List.mem_singleton.mp hc).symm
    subst ha
    exact ⟨Var.x, by simp [Term.vars]⟩
  | [a, b], _, hc =>
    rcases a with v | d <;> rcases b with w | e
    · simp at hc
    · cases v
      · exact ⟨Var.y, by simp [Term.vars]⟩
      · exact ⟨Var.x, by simp [Term.vars]⟩
    · cases w
      · exact ⟨Var.y, by simp [Term.vars]⟩
      · exact ⟨Var.x, by simp [Term.vars]⟩
    · exact ⟨Var.x, by simp [Term.vars]⟩

/-- Paper: "so an atom with a constant lacks at least one of the variables."
Paper uses: none -/
theorem ConstantElimination.step2 (φ : Formula ν κ) (har : ∀ p ∈ φ.preds, p.2 = 1 ∨ p.2 = 2)
    (γ : Atom ν κ) (hγ : ∀ P ts, γ = Atom.rel P ts → (P, ts.length) ∈ φ.preds)
    (c : κ) (hc : c ∈ γ.consts) :
    ∃ u : Var, u ∉ γ.vars := by
  obtain ⟨t, ht, hct⟩ := hc
  have htc : t = Term.const c := by
    cases t with
    | var v => exact absurd hct (Set.notMem_empty c)
    | const d =>
      have hcd : c = d := hct
      rw [hcd]
  rw [htc] at ht
  have hlen : γ.terms.length ≤ 2 := by
    cases γ with
    | eq s t => exact le_refl 2
    | ord o s t => exact le_refl 2
    | rel P ts =>
      have h12 : ts.length = 1 ∨ ts.length = 2 := har _ (hγ P ts rfl)
      have hterms : (Atom.rel P ts).terms = ts := rfl
      rw [hterms]
      omega
  obtain ⟨u, hu⟩ := ConstantElimination.short_list_lacks γ.terms hlen c ht
  refine ⟨u, ?_⟩
  rintro ⟨s, hs, hus⟩
  exact hu s hs hus

/--
---
conclusion: Lax238815.ConstantElimination.lacks_variable
---
The paper derives this from the first clause ("so") and cites [Pratt-Hartmann 2023,
Lem. 3.6]. The atom has at most two terms and one of them is the constant, so at most one of
the two variables occurs in it.
-/
theorem ConstantElimination.lacks_variable (φ : Formula ν κ)
    (har : ∀ p ∈ φ.preds, p.2 = 1 ∨ p.2 = 2)
    (γ : Atom ν κ) (hγ : ∀ P ts, γ = Atom.rel P ts → (P, ts.length) ∈ φ.preds)
    (c : κ) (hc : c ∈ γ.consts) :
    ∃ u : Var, u ∉ γ.vars := by
  -- paper: "so an atom with a constant lacks at least one of the variables."
  exact Lax238815Proofs.ConstantElimination.step2 φ har γ hγ c hc

/-- Paper: "For every constant c we take a fresh unary predicate P_c, which is to hold for c
only."
Paper uses: none -/
theorem ConstantElimination.step3 {A : Type} (φ : Formula ν κ) (𝔄 : Struct ν κ A) :
    ConstantElimination.Intended φ 𝔄 (ConstantElimination.expand 𝔄) := by
  refine ⟨fun P => rfl, rfl, fun c _ a => ?_⟩
  show ([a] = [𝔄.const c]) ↔ a = 𝔄.const c
  simp

/-- `P_c(u)` holds under an assignment if and only if `P_c` holds for the value of `u`. -/
theorem ConstantElimination.sat_mark {A : Type} (𝔅 : Struct (ν ⊕ κ) κ A) (g : Var → A)
    (c : κ) (u : Var) : 𝔅.Sat g (mark c u) ↔ 𝔅.rel (Sum.inr c) [g u] :=
  Iff.rfl

/-- The conjunct `∃x P_c(x)` says that `P_c` holds for some element. -/
theorem ConstantElimination.sat_someMark {A : Type} (𝔅 : Struct (ν ⊕ κ) κ A) (g : Var → A)
    (c : κ) : 𝔅.Sat g (someMark c) ↔ ∃ a : A, 𝔅.rel (Sum.inr c) [a] := by
  show (∃ a : A, 𝔅.Sat (Function.update g Var.x a) (mark c Var.x)) ↔ _
  simp only [ConstantElimination.sat_mark, Function.update_self]

/-- The conjunct `∀x∀y (P_c(x) ∧ P_c(y) → x = y)` says that `P_c` holds for at most one
element. -/
theorem ConstantElimination.sat_oneMark {A : Type} (𝔅 : Struct (ν ⊕ κ) κ A) (g : Var → A)
    (c : κ) : 𝔅.Sat g (oneMark c) ↔
      ∀ a b : A, 𝔅.rel (Sum.inr c) [a] → 𝔅.rel (Sum.inr c) [b] → a = b := by
  have hxy : Var.x ≠ Var.y := by
    intro h
    cases h
  show (∀ a b : A,
      ¬ (𝔅.Sat (Function.update (Function.update g Var.x a) Var.y b) (mark c Var.x) ∧
        𝔅.Sat (Function.update (Function.update g Var.x a) Var.y b) (mark c Var.y)) ∨
      Function.update (Function.update g Var.x a) Var.y b Var.x =
        Function.update (Function.update g Var.x a) Var.y b Var.y) ↔ _
  simp only [ConstantElimination.sat_mark, Function.update_self,
    Function.update_of_ne hxy, not_and]
  constructor
  · intro h a b ha hb
    rcases h a b with h' | h'
    · exact absurd hb (h' ha)
    · exact h'
  · intro h a b
    by_cases ha : 𝔅.rel (Sum.inr c) [a]
    · by_cases hb : 𝔅.rel (Sum.inr c) [b]
      · exact Or.inr (h a b ha hb)
      · exact Or.inl (fun _ => hb)
    · exact Or.inl (fun ha' => absurd ha' ha)

/-- The conjunct `∀x ¬(P_c(x) ∧ P_d(x))` says that `P_c` and `P_d` hold for no common
element. -/
theorem ConstantElimination.sat_apartMarks {A : Type} (𝔅 : Struct (ν ⊕ κ) κ A)
    (g : Var → A) (c d : κ) : 𝔅.Sat g (apartMarks c d) ↔
      ∀ a : A, ¬ (𝔅.rel (Sum.inr c) [a] ∧ 𝔅.rel (Sum.inr d) [a]) := by
  show (∀ a : A, ¬ (𝔅.Sat (Function.update g Var.x a) (mark c Var.x) ∧
      𝔅.Sat (Function.update g Var.x a) (mark d Var.x))) ↔ _
  simp only [ConstantElimination.sat_mark, Function.update_self]

/-- Paper: "In every model of these conjuncts, we can read off the constants from the
predicates P_c,"
Paper uses: none -/
theorem ConstantElimination.step4 {B : Type} [Finite B] [Nonempty B] (φ : Formula ν κ)
    (𝔅 : Struct (ν ⊕ κ) κ B) (h𝔅 : ∀ σ ∈ Added φ, 𝔅.Models σ) :
    (∀ c ∈ φ.consts, ∃! b : B, 𝔅.rel (Sum.inr c) [b]) ∧
      ∀ c ∈ φ.consts, ∀ d ∈ φ.consts, c ≠ d →
        ¬ ∃ b : B, 𝔅.rel (Sum.inr c) [b] ∧ 𝔅.rel (Sum.inr d) [b] := by
  have g₀ : Var → B := fun _ => Classical.arbitrary B
  constructor
  · intro c hc
    have h1 := (ConstantElimination.sat_someMark 𝔅 g₀ c).mp
      (h𝔅 (someMark c) (Or.inl ⟨c, hc, Or.inl rfl⟩) g₀)
    have h2 := (ConstantElimination.sat_oneMark 𝔅 g₀ c).mp
      (h𝔅 (oneMark c) (Or.inl ⟨c, hc, Or.inr rfl⟩) g₀)
    obtain ⟨b, hb⟩ := h1
    exact ⟨b, hb, fun b' hb' => h2 b' b hb' hb⟩
  · rintro c hc d hd hne ⟨b, hb⟩
    exact (ConstantElimination.sat_apartMarks 𝔅 g₀ c d).mp
      (h𝔅 (apartMarks c d) (Or.inr ⟨c, hc, d, hd, hne, rfl⟩) g₀) b hb

/--
---
conclusion: Lax238815.ConstantElimination.read_off
---
The paper states this without proof.
The evident argument: the conjuncts `∃x P_c(x)` and `∀x∀y (P_c(x) ∧ P_c(y) → x = y)` give
exactly one element for `P_c`, and the conjunct `∀x ¬(P_c(x) ∧ P_d(x))` keeps `P_c` and `P_d`
apart.
-/
theorem ConstantElimination.read_off {B : Type} [Finite B] [Nonempty B] (φ : Formula ν κ)
    (𝔅 : Struct (ν ⊕ κ) κ B) (h𝔅 : ∀ σ ∈ Added φ, 𝔅.Models σ) :
    (∀ c ∈ φ.consts, ∃! b : B, 𝔅.rel (Sum.inr c) [b]) ∧
      ∀ c ∈ φ.consts, ∀ d ∈ φ.consts, c ≠ d →
        ¬ ∃ b : B, 𝔅.rel (Sum.inr c) [b] ∧ 𝔅.rel (Sum.inr d) [b] := by
  -- paper: "In every model of these conjuncts, we can read off the constants from the
  -- predicates P_c,"
  exact Lax238815Proofs.ConstantElimination.step4 φ 𝔅 h𝔅

/-- Paper: "In every model of these conjuncts, we can read off the constants from the
predicates P_c,"
Here the constants that are read off are put into a structure `𝔄`: it keeps the old symbols
of `𝔅`, and a constant `c` of `φ` denotes the one element for which `P_c` holds.
Paper uses: Lax238815.ConstantElimination.read_off -/
theorem ConstantElimination.step5 {A : Type} [Finite A] [Nonempty A] (φ : Formula ν κ)
    (𝔅 : Struct (ν ⊕ κ) κ A) (h𝔅 : ∀ σ ∈ Added φ, 𝔅.Models σ) :
    ∃ 𝔄 : Struct ν κ A, ConstantElimination.Intended φ 𝔄 𝔅 ∧
      ∀ c ∈ φ.consts, ∀ d ∈ φ.consts, 𝔄.const c = 𝔄.const d → c = d := by
  classical
  obtain ⟨huniq, hapart⟩ := Lax238815.ConstantElimination.read_off φ 𝔅 h𝔅
  let k : κ → A := fun c =>
    if h : ∃ b, 𝔅.rel (Sum.inr c) [b] then h.choose else Classical.arbitrary A
  have hk : ∀ c ∈ φ.consts, ∀ a : A, 𝔅.rel (Sum.inr c) [a] ↔ a = k c := by
    intro c hc a
    obtain ⟨b, hb, hb'⟩ := huniq c hc
    have hex : ∃ b, 𝔅.rel (Sum.inr c) [b] := ⟨b, hb⟩
    have hkc : k c = b := by
      simp only [k, dif_pos hex]
      exact hb' _ hex.choose_spec
    rw [hkc]
    exact ⟨fun ha => hb' a ha, fun ha => ha ▸ hb⟩
  refine ⟨
    { rel := fun P => 𝔅.rel (Sum.inl P)
      const := k
      ord := 𝔅.ord }, ⟨fun P => rfl, rfl, hk⟩, ?_⟩
  intro c hc d hd hcd
  by_contra hne
  exact hapart c hc d hd hne ⟨k c, (hk c hc _).mpr rfl, (hk d hd _).mpr hcd⟩

/-- Paper: "No step reinterprets a distinguished symbol, so all structures stay ordered."
The sentence stands at the beginning of the proof of Fact 2.1, before Step 1.
Paper uses: none -/
theorem ConstantElimination.stay_ordered {A : Type} (O : Set OrdSym) (φ : Formula ν κ)
    (𝔄 : Struct ν κ A) (𝔅 : Struct (ν ⊕ κ) κ A)
    (h : ConstantElimination.Intended φ 𝔄 𝔅) :
    Ordered O 𝔅 ↔ Ordered O 𝔄 := by
  unfold Ordered
  rw [h.2.1]

/-- A term without constants has the same value in both structures. -/
theorem ConstantElimination.val_of_no_consts {A : Type} (𝔄 : Struct ν κ A)
    (𝔅 : Struct (ν ⊕ κ) κ A) (g : Var → A) (t : Term κ) (ht : t.consts = ∅) :
    𝔅.val g t = 𝔄.val g t := by
  cases t with
  | var v => rfl
  | const c => exact absurd ht (Set.singleton_ne_empty c)

/-- A term in which `u` does not occur keeps its value when `c` is replaced by `u` and `u`
takes the value of `c`. -/
theorem ConstantElimination.val_replTerm [DecidableEq κ] {A : Type} (𝔄 : Struct ν κ A)
    (g : Var → A) (c : κ) (u : Var) (t : Term κ) (hu : u ∉ t.vars) :
    𝔄.val (Function.update g u (𝔄.const c)) (replTerm c u t) = 𝔄.val g t := by
  cases t with
  | var v =>
    have hvu : v ≠ u := by
      intro h
      exact hu (h ▸ Set.mem_singleton v)
    show Function.update g u (𝔄.const c) v = g v
    exact Function.update_of_ne hvu _ _
  | const d =>
    by_cases h : d = c
    · subst h
      simp [replTerm, Struct.val]
    · simp [replTerm, h, Struct.val]

/-- An atom in which `u` does not occur keeps its truth value when `c` is replaced by `u`
and `u` takes the value of `c`. -/
theorem ConstantElimination.holds_replAtom [DecidableEq κ] {A : Type} (𝔄 : Struct ν κ A)
    (g : Var → A) (c : κ) (u : Var) (γ : Atom ν κ) (hu : u ∉ γ.vars) :
    𝔄.HoldsAtom (Function.update g u (𝔄.const c)) (replAtom c u γ) ↔ 𝔄.HoldsAtom g γ := by
  have hterm : ∀ t ∈ γ.terms,
      𝔄.val (Function.update g u (𝔄.const c)) (replTerm c u t) = 𝔄.val g t :=
    fun t ht => ConstantElimination.val_replTerm 𝔄 g c u t (fun h => hu ⟨t, ht, h⟩)
  cases γ with
  | eq s t =>
    show 𝔄.val _ (replTerm c u s) = 𝔄.val _ (replTerm c u t) ↔ 𝔄.val g s = 𝔄.val g t
    rw [hterm s (List.mem_cons_self), hterm t (List.mem_cons_of_mem _ List.mem_cons_self)]
  | ord o s t =>
    show 𝔄.ord o (𝔄.val _ (replTerm c u s)) (𝔄.val _ (replTerm c u t)) ↔
      𝔄.ord o (𝔄.val g s) (𝔄.val g t)
    rw [hterm s (List.mem_cons_self), hterm t (List.mem_cons_of_mem _ List.mem_cons_self)]
  | rel P ts =>
    show 𝔄.rel P ((ts.map (replTerm c u)).map (𝔄.val _)) ↔ 𝔄.rel P (ts.map (𝔄.val g))
    have hmap : (ts.map (replTerm c u)).map (𝔄.val (Function.update g u (𝔄.const c))) =
        ts.map (𝔄.val g) := by
      rw [List.map_map]
      exact List.map_congr_left (fun t ht => hterm t ht)
    rw [hmap]

/-- Replacing `c` by `u` brings no new constants into an atom. -/
theorem ConstantElimination.consts_replAtom [DecidableEq κ] (c : κ) (u : Var)
    (γ : Atom ν κ) : (replAtom c u γ).consts ⊆ γ.consts := by
  rintro d ⟨t, ht, hd⟩
  have hterms : (replAtom c u γ).terms = γ.terms.map (replTerm c u) := by
    cases γ <;> rfl
  rw [hterms, List.mem_map] at ht
  obtain ⟨s, hs, rfl⟩ := ht
  refine ⟨s, hs, ?_⟩
  cases s with
  | var v => exact absurd hd (Set.notMem_empty d)
  | const e =>
    by_cases h : e = c
    · rw [h] at hd
      simp [replTerm, Term.consts] at hd
    · simpa [replTerm, h] using hd

/-- When `P_c` holds for `c` only, for every constant `c` of the atom `γ`, the formula that
the replacements make of `γ` has the truth value of `γ` under every assignment. -/
theorem ConstantElimination.same_truth_atom [DecidableEq κ] {A : Type} (𝔄 : Struct ν κ A)
    (𝔅 : Struct (ν ⊕ κ) κ A) (hrel : ∀ P : ν, 𝔅.rel (Sum.inl P) = 𝔄.rel P)
    (hord : 𝔅.ord = 𝔄.ord) (γ : Atom ν κ) (ψ : Formula (ν ⊕ κ) κ) (h : ElimAtom γ ψ) :
    (∀ c ∈ γ.consts, ∀ a : A, 𝔅.rel (Sum.inr c) [a] ↔ a = 𝔄.const c) →
      ∀ g : Var → A, 𝔅.Sat g ψ ↔ 𝔄.HoldsAtom g γ := by
  induction h with
  | done γ hγ =>
    intro _ g
    have hval : ∀ t ∈ γ.terms, 𝔅.val g t = 𝔄.val g t := by
      intro t ht
      refine ConstantElimination.val_of_no_consts 𝔄 𝔅 g t (Set.eq_empty_iff_forall_notMem.mpr ?_)
      intro d hd
      have hdγ : d ∈ γ.consts := ⟨t, ht, hd⟩
      rw [hγ] at hdγ
      exact hdγ
    cases γ with
    | eq s t =>
      show 𝔅.val g s = 𝔅.val g t ↔ 𝔄.val g s = 𝔄.val g t
      rw [hval s (List.mem_cons_self), hval t (List.mem_cons_of_mem _ List.mem_cons_self)]
    | ord o s t =>
      show 𝔅.ord o (𝔅.val g s) (𝔅.val g t) ↔ 𝔄.ord o (𝔄.val g s) (𝔄.val g t)
      rw [hord, hval s (List.mem_cons_self), hval t (List.mem_cons_of_mem _ List.mem_cons_self)]
    | rel P ts =>
      show 𝔅.rel (Sum.inl P) (ts.map (𝔅.val g)) ↔ 𝔄.rel P (ts.map (𝔄.val g))
      have hmap : ts.map (𝔅.val g) = ts.map (𝔄.val g) := List.map_congr_left hval
      rw [hrel, hmap]
  | step γ c u ψ hc hu _ ih =>
    intro hP g
    have ih' := ih (fun d hd => hP d (ConstantElimination.consts_replAtom c u γ hd))
    show (∃ a : A, 𝔅.Sat (Function.update g u a) (mark c u) ∧
      𝔅.Sat (Function.update g u a) ψ) ↔ 𝔄.HoldsAtom g γ
    constructor
    · rintro ⟨a, ha, hψ⟩
      rw [ConstantElimination.sat_mark, Function.update_self] at ha
      have hac : a = 𝔄.const c := (hP c hc a).mp ha
      rw [hac] at hψ
      exact (ConstantElimination.holds_replAtom 𝔄 g c u γ hu).mp ((ih' _).mp hψ)
    · intro hγ
      refine ⟨𝔄.const c, ?_,
        (ih' _).mpr ((ConstantElimination.holds_replAtom 𝔄 g c u γ hu).mpr hγ)⟩
      rw [ConstantElimination.sat_mark, Function.update_self]
      exact (hP c hc _).mpr rfl

/-- When `P_c` holds for `c` only, for every constant `c` of `φ`, the formula `φ'` has the
truth value of `φ` under every assignment: induction on subformulas. -/
theorem ConstantElimination.same_truth_formula [DecidableEq κ] {A : Type}
    (𝔄 : Struct ν κ A) (𝔅 : Struct (ν ⊕ κ) κ A)
    (hrel : ∀ P : ν, 𝔅.rel (Sum.inl P) = 𝔄.rel P) (hord : 𝔅.ord = 𝔄.ord)
    (φ : Formula ν κ) (φ' : Formula (ν ⊕ κ) κ) (h : Elim φ φ') :
    (∀ c ∈ φ.consts, ∀ a : A, 𝔅.rel (Sum.inr c) [a] ↔ a = 𝔄.const c) →
      ∀ g : Var → A, 𝔅.Sat g φ' ↔ 𝔄.Sat g φ := by
  induction h with
  | verum =>
    intro _ g
    exact Iff.rfl
  | atom γ ψ h =>
    intro hP g
    exact ConstantElimination.same_truth_atom 𝔄 𝔅 hrel hord γ ψ h
      (fun c hc => hP c ⟨γ, Set.mem_singleton γ, hc⟩) g
  | neg φ φ' _ ih =>
    intro hP g
    exact not_congr (ih hP g)
  | and φ ψ φ' ψ' _ _ ih₁ ih₂ =>
    intro hP g
    exact and_congr
      (ih₁ (fun c hc => hP c (hc.elim fun a ha => ⟨a, Or.inl ha.1, ha.2⟩)) g)
      (ih₂ (fun c hc => hP c (hc.elim fun a ha => ⟨a, Or.inr ha.1, ha.2⟩)) g)
  | or φ ψ φ' ψ' _ _ ih₁ ih₂ =>
    intro hP g
    exact or_congr
      (ih₁ (fun c hc => hP c (hc.elim fun a ha => ⟨a, Or.inl ha.1, ha.2⟩)) g)
      (ih₂ (fun c hc => hP c (hc.elim fun a ha => ⟨a, Or.inr ha.1, ha.2⟩)) g)
  | ex v φ φ' _ ih =>
    intro hP g
    exact exists_congr (fun a => ih hP _)
  | all v φ φ' _ ih =>
    intro hP g
    exact forall_congr' (fun a => ih hP _)
  | exGe n v φ φ' _ ih =>
    intro hP g
    exact exists_congr (fun s => and_congr Iff.rfl
      (forall_congr' fun a => forall_congr' fun _ => ih hP _))

/-- Not in the paper: when every `P_c` holds for `c` only, an atom `γ` and the formula
`∃u (P_c(u) ∧ γ')` that replaces it have the same truth value under every assignment, as
`u` does not occur in `γ`; by induction on subformulas, so have `φ` and `φ'`.
The paper says this of the atoms later, in the proof of the corollary on `C²` that follows
Fact 2.1: the structures of Steps 2 and 3 "preserve the domain and the truth value of every
atom under every assignment".
Paper uses: none -/
theorem ConstantElimination.same_truth [DecidableEq κ] {A : Type} (φ : Formula ν κ)
    (φ' : Formula (ν ⊕ κ) κ) (helim : Elim φ φ') (𝔄 : Struct ν κ A)
    (𝔅 : Struct (ν ⊕ κ) κ A) (h : ConstantElimination.Intended φ 𝔄 𝔅) (g : Var → A) :
    𝔅.Sat g φ' ↔ 𝔄.Sat g φ := by
  exact ConstantElimination.same_truth_formula 𝔄 𝔅 h.1 h.2.1 φ φ' helim h.2.2 g

/-- Not in the paper: when every `P_c` holds for `c` only and distinct constants denote
distinct elements, the added conjuncts hold.
The paper requires after Step 1 that distinct constants denote distinct elements: "We require
this from now on, and identify constants with the elements they denote."
Paper uses: none -/
theorem ConstantElimination.added_hold {A : Type} (φ : Formula ν κ) (𝔄 : Struct ν κ A)
    (𝔅 : Struct (ν ⊕ κ) κ A) (h : ConstantElimination.Intended φ 𝔄 𝔅)
    (hdist : ∀ c ∈ φ.consts, ∀ d ∈ φ.consts, 𝔄.const c = 𝔄.const d → c = d) :
    ∀ σ ∈ Added φ, 𝔅.Models σ := by
  intro σ hσ g
  rcases hσ with ⟨c, hc, rfl | rfl⟩ | ⟨c, hc, d, hd, hne, rfl⟩
  · rw [ConstantElimination.sat_someMark]
    exact ⟨𝔄.const c, (h.2.2 c hc _).mpr rfl⟩
  · rw [ConstantElimination.sat_oneMark]
    intro a b ha hb
    rw [(h.2.2 c hc a).mp ha, (h.2.2 c hc b).mp hb]
  · rw [ConstantElimination.sat_apartMarks]
    rintro a ⟨ha, hb⟩
    exact hne (hdist c hc d hd
      (((h.2.2 c hc a).mp ha).symm.trans ((h.2.2 d hd a).mp hb)))

/-- Paper: "Now every predicate has arity 1 or 2, so an atom with a constant lacks at least
one of the variables."
Paper uses: Lax238815.ConstantElimination.lacks_variable -/
theorem ConstantElimination.step6 (φ : Formula ν κ) (har : ∀ p ∈ φ.preds, p.2 = 1 ∨ p.2 = 2)
    (γ : Atom ν κ) (hγ : ∀ P ts, γ = Atom.rel P ts → (P, ts.length) ∈ φ.preds)
    (c : κ) (hc : c ∈ γ.consts) :
    ∃ u : Var, u ∉ γ.vars := by
  exact Lax238815.ConstantElimination.lacks_variable φ har γ hγ c hc

/-- The number of occurrences of constants in a list of terms. -/
def ConstantElimination.constOccs : List (Term κ) → ℕ
  | [] => 0
  | Term.var _ :: l => ConstantElimination.constOccs l
  | Term.const _ :: l => ConstantElimination.constOccs l + 1

/-- Replacing `c` by `u` brings no new occurrences of constants into a list of terms. -/
theorem ConstantElimination.constOccs_replTerm_le [DecidableEq κ] (c : κ) (u : Var)
    (l : List (Term κ)) :
    ConstantElimination.constOccs (l.map (replTerm c u)) ≤ ConstantElimination.constOccs l := by
  induction l with
  | nil => exact le_refl _
  | cons t l ih =>
    cases t with
    | var v => exact ih
    | const d =>
      by_cases h : d = c
      · simp only [List.map_cons, replTerm, if_pos h, ConstantElimination.constOccs]
        omega
      · simp only [List.map_cons, replTerm, if_neg h, ConstantElimination.constOccs]
        omega

/-- Replacing `c` by `u` in a list of terms that contains `c` leaves fewer occurrences of
constants. -/
theorem ConstantElimination.constOccs_replTerm_lt [DecidableEq κ] (c : κ) (u : Var)
    (l : List (Term κ)) (h : ∃ t ∈ l, c ∈ t.consts) :
    ConstantElimination.constOccs (l.map (replTerm c u)) < ConstantElimination.constOccs l := by
  induction l with
  | nil =>
    obtain ⟨t, ht, _⟩ := h
    exact absurd ht List.not_mem_nil
  | cons t l ih =>
    obtain ⟨s, hs, hc⟩ := h
    rcases List.mem_cons.mp hs with rfl | hs
    · cases s with
      | var v => exact absurd hc (Set.notMem_empty c)
      | const d =>
        have hcd : c = d := hc
        have hle := ConstantElimination.constOccs_replTerm_le c u l
        simp only [List.map_cons, replTerm, if_pos hcd.symm, ConstantElimination.constOccs]
        omega
    · have hlt := ih ⟨s, hs, hc⟩
      cases t with
      | var v => exact hlt
      | const d =>
        by_cases h : d = c
        · simp only [List.map_cons, replTerm, if_pos h, ConstantElimination.constOccs]
          omega
        · simp only [List.map_cons, replTerm, if_neg h, ConstantElimination.constOccs]
          omega

/-- Replacing `c` by `u` keeps the predicate of an atom and the number of its arguments. -/
theorem ConstantElimination.pred_replAtom [DecidableEq κ] (φ : Formula ν κ) (c : κ) (u : Var)
    (γ : Atom ν κ) (hγ : ∀ P ts, γ = Atom.rel P ts → (P, ts.length) ∈ φ.preds) :
    ∀ P ts, replAtom c u γ = Atom.rel P ts → (P, ts.length) ∈ φ.preds := by
  intro P ts h
  cases γ with
  | eq s t => cases h
  | ord o s t => cases h
  | rel Q us =>
    have h' : Atom.rel Q (us.map (replTerm c u)) = Atom.rel P ts := h
    have hinj := Atom.rel.inj h'
    rw [← hinj.1, ← hinj.2, List.length_map]
    exact hγ Q us rfl

/-- If an atom with a constant lacks a variable, then the replacements of an atom with at
most `n` occurrences of constants can be made until it contains no constant. -/
theorem ConstantElimination.elimAtom_of_bound [DecidableEq κ] (φ : Formula ν κ)
    (hlacks : ∀ γ : Atom ν κ, (∀ P ts, γ = Atom.rel P ts → (P, ts.length) ∈ φ.preds) →
      ∀ c ∈ γ.consts, ∃ u : Var, u ∉ γ.vars) :
    ∀ (n : ℕ) (γ : Atom ν κ), ConstantElimination.constOccs γ.terms ≤ n →
      (∀ P ts, γ = Atom.rel P ts → (P, ts.length) ∈ φ.preds) →
        ∃ ψ : Formula (ν ⊕ κ) κ, ElimAtom γ ψ := by
  intro n
  induction n with
  | zero =>
    intro γ hn _
    by_cases h0 : γ.consts = ∅
    · exact ⟨_, ElimAtom.done γ h0⟩
    · obtain ⟨c, hc⟩ := Set.nonempty_iff_ne_empty.mpr h0
      have hlt := ConstantElimination.constOccs_replTerm_lt c Var.x γ.terms hc
      omega
  | succ n ih =>
    intro γ hn hγ
    by_cases h0 : γ.consts = ∅
    · exact ⟨_, ElimAtom.done γ h0⟩
    · obtain ⟨c, hc⟩ := Set.nonempty_iff_ne_empty.mpr h0
      obtain ⟨u, hu⟩ := hlacks γ hγ c hc
      have hlt := ConstantElimination.constOccs_replTerm_lt c u γ.terms hc
      rw [← FormulaFacts.terms_replAtom] at hlt
      obtain ⟨ψ, hψ⟩ := ih (replAtom c u γ) (by omega)
        (ConstantElimination.pred_replAtom φ c u γ hγ)
      exact ⟨_, ElimAtom.step γ c u ψ hc hu hψ⟩

/-- Paper: "As long as some atom γ contains a constant c, we replace γ by ∃u (P_c(u) ∧ γ'),
where u ∈ {x, y} does not occur in γ, and γ' is γ with c replaced by u."
The sentence says how the replacements are made. Here it is read as a claim, and this is a
reading, since the paper does not state the claim: the replacements of an atom can be made
until it contains no constant. The sentence takes for granted that a variable `u` as required
exists at every stage. The reason for this is, on this reading, the first sentence of Step 3,
which is the hypothesis `hlacks`. The evident argument: a replacement keeps the predicate of
the atom and the number of its arguments, so `hlacks` applies at every stage, and it leaves
fewer occurrences of constants in the atom, so the replacements come to a stop.
Paper uses: none -/
theorem ConstantElimination.step7 [DecidableEq κ] (φ : Formula ν κ)
    (hlacks : ∀ γ : Atom ν κ, (∀ P ts, γ = Atom.rel P ts → (P, ts.length) ∈ φ.preds) →
      ∀ c ∈ γ.consts, ∃ u : Var, u ∉ γ.vars)
    (γ : Atom ν κ) (hγ : ∀ P ts, γ = Atom.rel P ts → (P, ts.length) ∈ φ.preds) :
    ∃ ψ : Formula (ν ⊕ κ) κ, ElimAtom γ ψ := by
  exact ConstantElimination.elimAtom_of_bound φ hlacks _ γ (le_refl _) hγ

/--
---
conclusion: Lax238815.ConstantElimination.elim_exists
assumptions:
  - Lax238815.ConstantElimination.lacks_variable
---
The paper does not state this as a sentence of its own. Its sentence "As long as some atom γ
contains a constant c, we replace γ by ∃u (P_c(u) ∧ γ') …" takes for granted that a variable
`u` as required exists at every stage. The reason for this is, on this reading, the first
sentence of Step 3: an atom with a constant lacks a variable. Not in the paper: the
replacements of one atom come to a stop, and an induction on subformulas carries them from the
atoms to the whole formula.
-/
theorem ConstantElimination.elim_exists [DecidableEq κ] (φ : Formula ν κ)
    (har : ∀ p ∈ φ.preds, p.2 = 1 ∨ p.2 = 2) :
    ∃ φ' : Formula (ν ⊕ κ) κ, Elim φ φ' := by
  -- paper: "Now every predicate has arity 1 or 2, so an atom with a constant lacks at least
  -- one of the variables."
  have hlacks : ∀ γ : Atom ν κ, (∀ P ts, γ = Atom.rel P ts → (P, ts.length) ∈ φ.preds) →
      ∀ c ∈ γ.consts, ∃ u : Var, u ∉ γ.vars :=
    fun γ hγ c hc => Lax238815Proofs.ConstantElimination.step6 φ har γ hγ c hc
  -- paper: "As long as some atom γ contains a constant c, we replace γ by ∃u (P_c(u) ∧ γ'),
  -- where u ∈ {x, y} does not occur in γ, and γ' is γ with c replaced by u."
  -- not in the paper: the sentence is read as a claim, that these replacements of an atom
  -- can be made until it contains no constant
  have hatom : ∀ γ : Atom ν κ, (∀ P ts, γ = Atom.rel P ts → (P, ts.length) ∈ φ.preds) →
      ∃ ψ : Formula (ν ⊕ κ) κ, ElimAtom γ ψ :=
    fun γ hγ => Lax238815Proofs.ConstantElimination.step7 φ hlacks γ hγ
  -- not in the paper: an induction on the subformulas `χ` of `φ` carries the replacements
  -- from the atoms to the whole formula, as `Elim` follows the structure of formulas
  have hsub : ∀ χ : Formula ν κ, χ.atoms ⊆ φ.atoms →
      ∃ χ' : Formula (ν ⊕ κ) κ, Elim χ χ' := by
    intro χ
    induction χ with
    | verum =>
      intro _
      exact ⟨_, Elim.verum⟩
    | atom γ =>
      intro hχ
      -- the predicate of an atom of `φ` is a predicate of `φ` with that number of arguments
      have hγ : ∀ P ts, γ = Atom.rel P ts → (P, ts.length) ∈ φ.preds :=
        fun P ts h => ⟨ts, h ▸ hχ (Set.mem_singleton γ), rfl⟩
      obtain ⟨ψ, hψ⟩ := hatom γ hγ
      exact ⟨ψ, Elim.atom γ ψ hψ⟩
    | neg χ ih =>
      intro hχ
      obtain ⟨χ', h⟩ := ih hχ
      exact ⟨_, Elim.neg χ χ' h⟩
    | and χ₁ χ₂ ih₁ ih₂ =>
      intro hχ
      obtain ⟨χ₁', h₁⟩ := ih₁ (fun _ ha => hχ (Or.inl ha))
      obtain ⟨χ₂', h₂⟩ := ih₂ (fun _ ha => hχ (Or.inr ha))
      exact ⟨_, Elim.and χ₁ χ₂ χ₁' χ₂' h₁ h₂⟩
    | or χ₁ χ₂ ih₁ ih₂ =>
      intro hχ
      obtain ⟨χ₁', h₁⟩ := ih₁ (fun _ ha => hχ (Or.inl ha))
      obtain ⟨χ₂', h₂⟩ := ih₂ (fun _ ha => hχ (Or.inr ha))
      exact ⟨_, Elim.or χ₁ χ₂ χ₁' χ₂' h₁ h₂⟩
    | ex v χ ih =>
      intro hχ
      obtain ⟨χ', h⟩ := ih hχ
      exact ⟨_, Elim.ex v χ χ' h⟩
    | all v χ ih =>
      intro hχ
      obtain ⟨χ', h⟩ := ih hχ
      exact ⟨_, Elim.all v χ χ' h⟩
    | exGe n v χ ih =>
      intro hχ
      obtain ⟨χ', h⟩ := ih hχ
      exact ⟨_, Elim.exGe n v χ χ' h⟩
  exact hsub φ (fun _ ha => ha)

/--
---
conclusion: Lax238815.ConstantElimination.constant_elimination
assumptions:
  - Lax238815.ConstantElimination.read_off
---
A model of the input is expanded so that every `P_c` holds for `c` only. In a model of the
output, the constants are read off from the predicates `P_c`. In both cases the two
structures have the same distinguished symbols, and every replaced atom keeps its truth
value, so the input holds in one if and only if the output holds in the other.
-/
theorem ConstantElimination [DecidableEq κ] (O : Set OrdSym) (φ : Formula ν κ)
    (_hφ : φ ∈ (C2 O : Set (Formula ν κ))) (_har : ∀ p ∈ φ.preds, p.2 = 1 ∨ p.2 = 2)
    (φ' : Formula (ν ⊕ κ) κ) (helim : Elim φ φ') :
    FaithfulFrom 1 (fun A => DistinctModelOn O A φ)
      (fun (_ : Unit) A => ∃ 𝔅 : Struct (ν ⊕ κ) κ A, IsOutputModel O φ φ' 𝔅) := by
  intro A _ hA
  -- not in the paper: a domain with at least one element is non-empty
  have hne : Nonempty A := (Nat.card_pos_iff.mp hA).1
  -- paper, before Step 1: "No step reinterprets a distinguished symbol, so all structures
  -- stay ordered."
  have hord : ∀ (𝔄 : Struct ν κ A) (𝔅 : Struct (ν ⊕ κ) κ A),
      Lax238815Proofs.ConstantElimination.Intended φ 𝔄 𝔅 → (Ordered O 𝔅 ↔ Ordered O 𝔄) :=
    fun 𝔄 𝔅 h => Lax238815Proofs.ConstantElimination.stay_ordered O φ 𝔄 𝔅 h
  -- not in the paper: the replaced atoms keep their truth values when every `P_c` holds for
  -- `c` only, and hence so does the sentence, by induction on subformulas
  have hsame : ∀ (𝔄 : Struct ν κ A) (𝔅 : Struct (ν ⊕ κ) κ A),
      Lax238815Proofs.ConstantElimination.Intended φ 𝔄 𝔅 →
        ∀ g : Var → A, 𝔅.Sat g φ' ↔ 𝔄.Sat g φ :=
    fun 𝔄 𝔅 h g => Lax238815Proofs.ConstantElimination.same_truth φ φ' helim 𝔄 𝔅 h g
  constructor
  · -- not in the paper: the direction from a model of the input to a model of the output;
    -- the paper only says how the fresh predicates are to be interpreted
    rintro ⟨𝔄, h𝔄ord, h𝔄, hdist⟩
    -- paper: "For every constant c we take a fresh unary predicate P_c, which is to hold
    -- for c only."
    have h3 : Lax238815Proofs.ConstantElimination.Intended φ 𝔄
        (Lax238815Proofs.ConstantElimination.expand 𝔄) :=
      Lax238815Proofs.ConstantElimination.step3 φ 𝔄
    -- not in the paper: the added conjuncts hold in the expansion, as distinct constants
    -- denote distinct elements (required after Step 1: "We require this from now on")
    have hadd : ∀ σ ∈ Added φ, (Lax238815Proofs.ConstantElimination.expand 𝔄).Models σ :=
      Lax238815Proofs.ConstantElimination.added_hold φ 𝔄 _ h3 hdist
    -- the expansion is an ordered model of the output
    exact ⟨(), Lax238815Proofs.ConstantElimination.expand 𝔄, (hord 𝔄 _ h3).mpr h𝔄ord,
      fun g => (hsame 𝔄 _ h3 g).mpr (h𝔄 g), hadd⟩
  · rintro ⟨_, 𝔅, h𝔅ord, h𝔅, hadd⟩
    -- paper: "In every model of these conjuncts, we can read off the constants from the
    -- predicates P_c,"
    obtain ⟨𝔄, h5, hdist⟩ := Lax238815Proofs.ConstantElimination.step5 φ 𝔅 hadd
    -- paper: "so the step is faithful."
    -- the structure read off is an ordered model of the input with distinct constants
    exact ⟨𝔄, (hord 𝔄 𝔅 h5).mp h𝔅ord, fun g => (hsame 𝔄 𝔅 h5 g).mp (h𝔅 g), hdist⟩

end Lax238815Proofs
