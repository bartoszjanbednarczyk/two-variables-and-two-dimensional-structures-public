import Mathlib.Tactic
import Lax238815.Scott
import Lax238815.EqualConstants
import Lax238815.ArityFaithful
import Lax238815.ConstantElimination
import Lax238815.QuantifierElimination
import Lax238815.Regrouping
import Lax238815Proofs.CodeFacts
import Lax238815Proofs.PolyTimeClosure
import Lax238815Proofs.PolyTimeIteration
import Lax238815Proofs.StepsOnTokens
import Lax238815Proofs.FormulaFacts

set_option linter.unusedVariables.analyzeTactics true

/-!
# Reduction to Scott normal form

Fact 2.1: a nondeterministic polynomial-time procedure turns a sentence `φ` of `FO²[O]` into
sentences in Scott normal form and of polynomial size, one of which has a finite ordered
model if and only if `φ` has one. The procedure of the paper first guesses a one-element
ordered structure and outputs `∀x∀y ⊤` if it satisfies `φ`. Otherwise it runs four steps:
it guesses which constants are equal, removes the predicates of arity `0` or at least `3`,
removes the constants, and removes the nested quantifiers. Each step is faithful, that is,
it preserves the existence of an ordered model on every finite domain with at least two
elements, and the last step outputs sentences in Scott normal form without one-element
models.
-/

namespace Lax238815Proofs

open Lax434930.PolynomialTime
open Lax238815.Syntax Lax238815.Semantics Lax238815.OrderedStructures
open Lax238815.ScottNormalForm Lax238815.SentenceCodes Lax238815.PolynomialTime
open Lax238815.FaithfulSteps Lax238815.EqualConstants Lax238815.ArityReduction
open Lax238815.ConstantElimination Lax238815.QuantifierElimination Lax238815.Regrouping

variable {ν κ : Type}

/-- `ψ` is the conjunction of the sentences of the set `S`, taken in some order and without
repetitions: the conjunction of a list without repetitions whose members are exactly the
sentences of `S`. -/
def Scott.IsConj (S : Set (Formula ν κ)) (ψ : Formula ν κ) : Prop :=
  ∃ l : List (Formula ν κ), l.Nodup ∧ (∀ σ, σ ∈ l ↔ σ ∈ S) ∧ ψ = Formula.bigAnd l

/-- `φ₂` is the output of Step 2 for the current sentence `φ`: the conjunction of
`∀x∀y φ̂` and of the sentences `(♥)` for all `γ ∈ Γ⁺` and all substitutions `ρ`. -/
def Scott.ArityOutput (φ : Formula ν κ) (φ₂ : Formula (ν ⊕ Atom ν κ) κ) : Prop :=
  Scott.IsConj
    {σ | σ = Formula.all Var.x (Formula.all Var.y (hat φ)) ∨
      ∃ γ ∈ GammaPlus φ, ∃ ρ, IsSubst φ ρ ∧ σ = heart γ ρ} φ₂

/-- `φ₃` is an output of Step 3 for the current sentence `φ`: the conjunction of a sentence
`φ'` obtained from `φ` by eliminating the constants from its atoms and of the conjuncts
added for the constants of `φ`. -/
def Scott.ConstOutput [DecidableEq κ] (φ : Formula ν κ) (φ₃ : Formula (ν ⊕ κ) κ) : Prop :=
  ∃ φ' : Formula (ν ⊕ κ) κ, Elim φ φ' ∧ Scott.IsConj {σ | σ = φ' ∨ σ ∈ Added φ} φ₃

/-- `φ₄` is an output of Step 4 for the current sentence `φ`: the replacements of the
subformulas `∃v η` by fresh unary predicates turn `φ` into a quantifier-free `φ₀`, with the
list `l` of sentences set aside, and `φ₄` is the sentence in Scott normal form obtained from
`φ₀` and `l` by renaming, regrouping and adding the conjuncts `x ≠ y`. -/
def Scott.QuantOutput (φ : Formula ν κ) (φ₄ : Formula (Name ν κ) κ) : Prop :=
  ∃ (φ₀ : Formula (Name ν κ) κ) (l : List (Var × Formula (Name ν κ) κ)),
    Run (start φ) φ₀ l ∧ φ₄ = scott (chi φ₀ l) (chis l)

/-- `ψ` is an output of the four steps on `φ` for the guess `r` of Step 1: Step 1 replaces
every constant `c` by `r c`, Step 2 turns the result into `φ₂`, Step 3 turns `φ₂` into `φ₃`,
Step 4 turns `φ₃` into `φ₄`, and `ψ` is `φ₄` with its predicate names numbered, distinct
names of `φ₄` by distinct numbers. -/
def Scott.RunOutput (φ : Formula ℕ ℕ) (r : ℕ → ℕ) (ψ : Formula ℕ ℕ) : Prop :=
  ∃ (φ₂ : Formula (ℕ ⊕ Atom ℕ ℕ) ℕ) (φ₃ : Formula ((ℕ ⊕ Atom ℕ ℕ) ⊕ ℕ) ℕ)
    (φ₄ : Formula (Name ((ℕ ⊕ Atom ℕ ℕ) ⊕ ℕ) ℕ) ℕ)
    (f : Name ((ℕ ⊕ Atom ℕ ℕ) ⊕ ℕ) ℕ → ℕ),
    Scott.ArityOutput (ren r φ) φ₂ ∧ Scott.ConstOutput φ₂ φ₃ ∧ Scott.QuantOutput φ₃ φ₄ ∧
      Set.InjOn f {P | ∃ n, (P, n) ∈ φ₄.preds} ∧ ψ = number f id φ₄

/-- `φ` has a one-element ordered model. -/
def Scott.OneModel (O : Set OrdSym) (φ : Formula ν κ) : Prop :=
  ∃ (A : Type) (_ : Finite A), Nat.card A = 1 ∧ ModelOn O A φ

/-- The sentence `∀x∀y ⊤`, written in Scott normal form: its universal conjunct is `⊤`, and
it has no existential conjuncts, so the empty conjunction `⊤` follows it. -/
def Scott.trivialOutput : Formula ℕ ℕ :=
  scott (m := 0) Formula.verum fun _ => Formula.verum

/-- The formula `∀x∀y ⊤` in Scott normal form, written out. -/
theorem Scott.trivialOutput_eq :
    Scott.trivialOutput = Formula.and (.all .x (.all .y .verum)) .verum := by
  simp [Scott.trivialOutput, scott, Formula.bigAnd]

/-- Numbering a sentence in Scott normal form numbers its conjuncts. -/
theorem Scott.number_scott (f : ν → ℕ) (g : κ → ℕ) {m : ℕ} (χ : Formula ν κ)
    (χs : Fin m → Formula ν κ) :
    number f g (scott χ χs) = scott (number f g χ) fun i => number f g (χs i) := by
  simp only [scott, number, StepsOnTokens.number_bigAnd, List.map_ofFn]
  rfl

/-- A numbered sentence of `FO²[O]` is a sentence of `FO²[O]`. -/
theorem Scott.number_mem_FO2 (O : Set OrdSym) (f : ν → ℕ) (g : κ → ℕ) (φ : Formula ν κ)
    (hφ : φ ∈ (FO2 O : Set (Formula ν κ))) :
    number f g φ ∈ (FO2 O : Set (Formula ℕ ℕ)) := by
  obtain ⟨⟨hsent, hord⟩, hcf⟩ := hφ
  refine ⟨⟨?_, ?_⟩, (FormulaFacts.countingFree_number f g φ).2 hcf⟩
  · show (number f g φ).freeVars = ∅
    rw [FormulaFacts.freeVars_number]
    exact hsent
  · rintro o ⟨s, t, hst⟩
    obtain ⟨b, hb, hab⟩ := (FormulaFacts.mem_atoms_number f g φ _).1 hst
    cases b with
    | eq s' t' => simp [numberAtom] at hab
    | ord o' s' t' =>
      simp only [numberAtom, Atom.ord.injEq] at hab
      exact hord ⟨s', t', hab.1 ▸ hb⟩
    | rel P ts => simp [numberAtom] at hab

/-- A numbered formula without constants whose predicates have arity `1` or `2` is again
such a formula. -/
theorem Scott.number_unaryBinary (f : ν → ℕ) (g : κ → ℕ) (φ : Formula ν κ)
    (hφ : φ.UnaryBinary) : (number f g φ).UnaryBinary := by
  obtain ⟨hc, hp⟩ := hφ
  constructor
  · refine Set.eq_empty_iff_forall_notMem.2 ?_
    rintro c ⟨a, ha, hca⟩
    obtain ⟨b, hb, rfl⟩ := (FormulaFacts.mem_atoms_number f g φ a).1 ha
    have hbc : b.consts = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.2 fun d hd => ?_
      have hd' : d ∈ φ.consts := ⟨b, hb, hd⟩
      rw [hc] at hd'
      exact hd'
    obtain ⟨t, ht, hct⟩ := hca
    have hterms : ∀ t ∈ b.terms, t.consts = ∅ := fun t ht =>
      Set.eq_empty_iff_forall_notMem.2 fun d hd => by
        have hd' : d ∈ b.consts := ⟨t, ht, hd⟩
        rw [hbc] at hd'
        exact hd'
    have hnum : ∀ t : Term κ, t.consts = ∅ → (numberTerm g t).consts = ∅ := fun t h => by
      cases t with
      | var v => rfl
      | const c => simp [Term.consts] at h
    have : ∃ t' ∈ b.terms, t = numberTerm g t' := by
      cases b <;> simpa [numberAtom, Atom.terms, eq_comm] using ht
    obtain ⟨t', ht', rfl⟩ := this
    rw [hnum t' (hterms t' ht')] at hct
    exact hct
  · rintro p ⟨ts, hat, hlen⟩
    obtain ⟨b, hb, hab⟩ := (FormulaFacts.mem_atoms_number f g φ _).1 hat
    cases b with
    | eq s' t' => simp [numberAtom] at hab
    | ord o' s' t' => simp [numberAtom] at hab
    | rel P ts' =>
      simp only [numberAtom, Atom.rel.injEq] at hab
      have := hp (P, ts'.length) ⟨ts', hb, rfl⟩
      rw [← hlen, ← hab.2, List.length_map]
      exact this

/-- A formula under `∀x∀y` has no free variables. -/
theorem Scott.freeVars_all_all (ψ : Formula ν κ) :
    (Formula.all Var.x (Formula.all Var.y ψ)).freeVars = ∅ := by
  ext v
  cases v <;> simp [Formula.freeVars]

/-- The image in `φ̂` of an atom whose predicate has arity `0` or at least `3`. -/
theorem Scott.hatAtom_rel_pos (R : ν) (ts : List (Term κ))
    (h : ts.length = 0 ∨ 3 ≤ ts.length) :
    hatAtom (Atom.rel R ts) =
      Formula.atom (Atom.rel (Sum.inr (Atom.rel R ts)) [Term.x, Term.y]) := by
  show (if ts.length = 0 ∨ 3 ≤ ts.length then _ else _) = _
  rw [if_pos h]
  rfl

/-- The image in `φ̂` of an atom whose predicate has arity `1` or `2`. -/
theorem Scott.hatAtom_rel_neg (R : ν) (ts : List (Term κ))
    (h : ¬ (ts.length = 0 ∨ 3 ≤ ts.length)) :
    hatAtom (Atom.rel R ts) = Formula.atom (Atom.rel (Sum.inl R) ts) := by
  show (if ts.length = 0 ∨ 3 ≤ ts.length then _ else _) = _
  rw [if_neg h]
  rfl

/-- The image of an atom in `φ̂` has no counting quantifiers. -/
theorem Scott.countingFree_hatAtom (b : Atom ν κ) : (hatAtom b).CountingFree := by
  cases b with
  | eq s t => trivial
  | ord o s t => trivial
  | rel R ts =>
    by_cases h : ts.length = 0 ∨ 3 ≤ ts.length
    · rw [Scott.hatAtom_rel_pos R ts h]
      trivial
    · rw [Scott.hatAtom_rel_neg R ts h]
      trivial

/-- `φ̂` has no counting quantifiers exactly when `φ` has none. -/
theorem Scott.countingFree_hat (φ : Formula ν κ) :
    (hat φ).CountingFree ↔ φ.CountingFree := by
  induction φ <;> simp [hat, Formula.CountingFree, Scott.countingFree_hatAtom, *]

/-- A distinguished atom of `φ̂` is an atom of `φ`. -/
theorem Scott.ord_of_hatAtom (b : Atom ν κ) (o : OrdSym) (s t : Term κ)
    (h : Atom.ord o s t ∈ (hatAtom b).atoms) : b = Atom.ord o s t := by
  rcases FormulaFacts.atoms_hatAtom b _ h with ⟨_, _, _, h'⟩ | ⟨_, _, _, rfl, h'⟩ |
    ⟨_, _, _, _, h'⟩ | ⟨_, _, _, _, h'⟩
  · cases h'
  · cases h'
    rfl
  · cases h'
  · cases h'

/-- A constant of an atom of `φ̂` is a constant of the atom of `φ` it comes from. -/
theorem Scott.consts_hatAtom (b : Atom ν κ) (a : Atom (ν ⊕ Atom ν κ) κ)
    (ha : a ∈ (hatAtom b).atoms) (c : κ) (hc : c ∈ a.consts) : c ∈ b.consts := by
  rcases FormulaFacts.atoms_hatAtom b a ha with ⟨_, _, rfl, rfl⟩ | ⟨_, _, _, rfl, rfl⟩ |
    ⟨_, _, rfl, _, rfl⟩ | ⟨_, _, rfl, _, rfl⟩
  · exact hc
  · exact hc
  · exact hc
  · obtain ⟨t, ht, hct⟩ := hc
    simp only [Atom.terms, Term.x, Term.y, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl <;> simp [Term.consts] at hct

/-- A constant of a sentence `(♥)` for a substitution is a constant of `φ`. -/
theorem Scott.consts_heart (φ : Formula ν κ) (γ : Atom ν κ) (ρ : Var → Term κ)
    (hρ : IsSubst φ ρ) (a : Atom (ν ⊕ Atom ν κ) κ) (ha : a ∈ (heart γ ρ).atoms) (c : κ)
    (hc : c ∈ a.consts) : c ∈ φ.consts := by
  have hsub : ∀ v, c ∈ (ρ v).consts → c ∈ φ.consts := fun v hv => by
    rcases hρ v with ⟨v', h⟩ | ⟨c', hc', h⟩
    · rw [h] at hv
      simp [Term.consts] at hv
    · rw [h] at hv
      simp only [Term.consts, Set.mem_singleton_iff] at hv
      rw [hv]
      exact hc'
  obtain ⟨t, ht, hct⟩ := hc
  rw [StepsOnTokens.atoms_heart] at ha
  rcases ha with rfl | rfl
  · simp only [Atom.terms, Term.x, Term.y, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl <;> simp [Term.consts] at hct
  · simp only [Atom.terms, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · exact hsub _ hct
    · exact hsub _ hct

/-- Every constant of `φ` occurs in the output of Step 2: in `φ̂`, or in a sentence `(♥)`. -/
theorem Scott.const_in_output (φ : Formula ν κ) (b : Atom ν κ) (hb : b ∈ φ.atoms) (c : κ)
    (hc : c ∈ b.consts) :
    (∃ a ∈ (hat φ).atoms, c ∈ a.consts) ∨
      ∃ γ ∈ GammaPlus φ, ∃ ρ, IsSubst φ ρ ∧ ∃ a ∈ (heart γ ρ).atoms, c ∈ a.consts := by
  have hcφ : c ∈ φ.consts := ⟨b, hb, hc⟩
  cases b with
  | eq s t =>
    exact Or.inl ⟨.eq s t, (FormulaFacts.mem_atoms_hat φ _).2 ⟨.eq s t, hb, by
      simp [hatAtom, Formula.atoms]⟩, hc⟩
  | ord o s t =>
    exact Or.inl ⟨.ord o s t, (FormulaFacts.mem_atoms_hat φ _).2 ⟨.ord o s t, hb, by
      simp [hatAtom, Formula.atoms]⟩, hc⟩
  | rel R ts =>
    by_cases h : ts.length = 0 ∨ 3 ≤ ts.length
    · right
      refine ⟨.rel R ts, ⟨.rel R ts, ⟨hb, R, ts, rfl, h⟩, fun v => .var v,
        fun v => Or.inl ⟨v, rfl⟩, (FormulaFacts.substAtom_var _).symm⟩,
        fun v => match v with
          | .x => .const c
          | .y => .var .y, ?_, .rel (Sum.inr (.rel R ts)) [.const c, .var .y], ?_, ?_⟩
      · intro v
        cases v
        · exact Or.inr ⟨c, hcφ, rfl⟩
        · exact Or.inl ⟨.y, rfl⟩
      · rw [StepsOnTokens.atoms_heart]
        exact Or.inr rfl
      · exact ⟨.const c, by simp [Atom.terms], by simp [Term.consts]⟩
    · left
      exact ⟨.rel (Sum.inl R) ts, (FormulaFacts.mem_atoms_hat φ _).2 ⟨.rel R ts, hb, by
        rw [Scott.hatAtom_rel_neg R ts h]
        simp [Formula.atoms]⟩, hc⟩

/-- A list without repetitions whose members lie in a finite set is no longer than the
set is large. -/
theorem Scott.length_le_ncard {α : Type} (l : List α) (hl : l.Nodup) (S : Set α)
    (hS : S.Finite) (h : ∀ a ∈ l, a ∈ S) : l.length ≤ S.ncard := by
  classical
  have h1 : (l.toFinset : Set α) ⊆ S := fun a ha => h a (by simpa using ha)
  have h2 := Set.ncard_le_ncard h1 hS
  rw [Set.ncard_coe_finset, List.toFinset_card_of_nodup hl] at h2
  exact h2

/-- The constants of a formula lie in a finite set with at most as many members as the
size of the formula. -/
theorem Scott.exists_finset_consts (φ : Formula ν κ) :
    ∃ s : Finset κ, (∀ c ∈ φ.consts, c ∈ s) ∧ s.card ≤ φ.size := by
  classical
  induction φ with
  | verum =>
    refine ⟨∅, ?_, by simp⟩
    rintro c ⟨a, ha, _⟩
    simp [Formula.atoms] at ha
  | atom a =>
    refine ⟨(a.terms.filterMap fun t => match t with
      | .const c => some c
      | .var _ => none).toFinset, ?_, ?_⟩
    · rintro c ⟨b, hb, t, ht, hct⟩
      simp only [Formula.atoms, Set.mem_singleton_iff] at hb
      subst hb
      cases t with
      | var v => simp [Term.consts] at hct
      | const d =>
        simp only [Term.consts, Set.mem_singleton_iff] at hct
        subst hct
        simp only [List.mem_toFinset, List.mem_filterMap]
        exact ⟨.const c, ht, rfl⟩
    · refine (List.toFinset_card_le _).trans ((List.length_filterMap_le _ _).trans ?_)
      cases a <;> simp [Atom.terms, Atom.size, Formula.size]
  | neg φ ih =>
    obtain ⟨s, h1, h2⟩ := ih
    exact ⟨s, h1, by simp only [Formula.size]; omega⟩
  | and φ ψ ih₁ ih₂ =>
    obtain ⟨s, h1, h2⟩ := ih₁
    obtain ⟨t, h3, h4⟩ := ih₂
    refine ⟨s ∪ t, ?_, ?_⟩
    · rintro c ⟨a, ha | ha, hc⟩
      · exact Finset.mem_union_left _ (h1 c ⟨a, ha, hc⟩)
      · exact Finset.mem_union_right _ (h3 c ⟨a, ha, hc⟩)
    · have := Finset.card_union_le s t
      simp only [Formula.size]
      omega
  | or φ ψ ih₁ ih₂ =>
    obtain ⟨s, h1, h2⟩ := ih₁
    obtain ⟨t, h3, h4⟩ := ih₂
    refine ⟨s ∪ t, ?_, ?_⟩
    · rintro c ⟨a, ha | ha, hc⟩
      · exact Finset.mem_union_left _ (h1 c ⟨a, ha, hc⟩)
      · exact Finset.mem_union_right _ (h3 c ⟨a, ha, hc⟩)
    · have := Finset.card_union_le s t
      simp only [Formula.size]
      omega
  | ex v φ ih =>
    obtain ⟨s, h1, h2⟩ := ih
    exact ⟨s, h1, by simp only [Formula.size]; omega⟩
  | all v φ ih =>
    obtain ⟨s, h1, h2⟩ := ih
    exact ⟨s, h1, by simp only [Formula.size]; omega⟩
  | exGe n v φ ih =>
    obtain ⟨s, h1, h2⟩ := ih
    exact ⟨s, h1, by simp only [Formula.size]; omega⟩

/-- A formula has finitely many constants, at most as many as its size. -/
theorem Scott.consts_finite_card (φ : Formula ν κ) :
    φ.consts.Finite ∧ φ.consts.ncard ≤ φ.size := by
  obtain ⟨s, h1, h2⟩ := Scott.exists_finset_consts φ
  have hsub : φ.consts ⊆ (s : Set κ) := fun c hc => h1 c hc
  refine ⟨s.finite_toSet.subset hsub, ?_⟩
  have h3 := Set.ncard_le_ncard hsub s.finite_toSet
  rw [Set.ncard_coe_finset] at h3
  exact h3.trans h2

/-- The image of an atom in `φ̂` is at most three times as large as the atom. -/
theorem Scott.size_hatAtom (b : Atom ν κ) : (hatAtom b).size ≤ 3 * b.size := by
  cases b with
  | eq s t => simp [hatAtom, Formula.size, Atom.size]
  | ord o s t => simp [hatAtom, Formula.size, Atom.size]
  | rel R ts =>
    by_cases h : ts.length = 0 ∨ 3 ≤ ts.length
    · rw [Scott.hatAtom_rel_pos R ts h]
      simp only [Formula.size, Atom.size, Term.x, Term.y, List.length_cons, List.length_nil]
      omega
    · rw [Scott.hatAtom_rel_neg R ts h]
      simp only [Formula.size, Atom.size]
      omega

/-- `φ̂` is at most three times as large as `φ`. -/
theorem Scott.size_hat (φ : Formula ν κ) : (hat φ).size ≤ 3 * φ.size := by
  induction φ with
  | verum => simp [hat, Formula.size]
  | atom a => exact Scott.size_hatAtom a
  | neg φ ih => simp only [hat, Formula.size]; omega
  | and φ ψ ih₁ ih₂ => simp only [hat, Formula.size]; omega
  | or φ ψ ih₁ ih₂ => simp only [hat, Formula.size]; omega
  | ex v φ ih => simp only [hat, Formula.size]; omega
  | all v φ ih => simp only [hat, Formula.size]; omega
  | exGe n v φ ih => simp only [hat, Formula.size]; omega

/-- The size of a sentence `(♥)`. -/
theorem Scott.size_heart (γ : Atom ν κ) (ρ : Var → Term κ) : (heart γ ρ).size = 21 := by
  simp [heart, Formula.iff, Formula.imp, Lax238815.ArityReduction.fresh, Formula.rel,
    Formula.size, Atom.size]

/-- The size of the output of Step 2. -/
theorem Scott.arity_size (φ : Formula ν κ) (φ₂ : Formula (ν ⊕ Atom ν κ) κ)
    (h₂ : Scott.ArityOutput φ φ₂) :
    φ₂.size ≤ 1 + (1 + φ.size * (φ.size + 2) ^ 2 * ((φ.size + 2) * (φ.size + 2))) *
      (1 + (3 * φ.size + 21)) := by
  classical
  obtain ⟨l, hnd, hl, rfl⟩ := h₂
  obtain ⟨hGfin, hGcard⟩ := Lax238815.ArityReduction.gammaPlus_card φ
  obtain ⟨hCfin, hCcard⟩ := Scott.consts_finite_card φ
  let T : Set (Term κ) :=
    insert (Term.var Var.x) (insert (Term.var Var.y) (Term.const '' φ.consts))
  have hTfin : T.Finite := ((hCfin.image _).insert _).insert _
  have hTcard : T.ncard ≤ φ.size + 2 := by
    have h1 : T.ncard ≤ (insert (Term.var Var.y) (Term.const '' φ.consts)).ncard + 1 :=
      Set.ncard_insert_le _ _
    have h2 : (insert (Term.var Var.y) (Term.const '' φ.consts)).ncard ≤
        (Term.const '' φ.consts).ncard + 1 := Set.ncard_insert_le _ _
    have h3 : (Term.const '' φ.consts).ncard ≤ φ.consts.ncard := Set.ncard_image_le hCfin
    omega
  have hT : ∀ ρ : Var → Term κ, IsSubst φ ρ → ∀ v, ρ v ∈ T := by
    intro ρ hρ v
    rcases hρ v with ⟨v', h⟩ | ⟨c, hc, h⟩
    · rw [h]
      cases v'
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
    · rw [h]
      exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨c, hc, rfl⟩)
  let F : Atom ν κ × (Term κ × Term κ) → Formula (ν ⊕ Atom ν κ) κ := fun q =>
    heart q.1 fun v => match v with
      | .x => q.2.1
      | .y => q.2.2
  let D : Set (Atom ν κ × (Term κ × Term κ)) := GammaPlus φ ×ˢ (T ×ˢ T)
  have hDfin : D.Finite := hGfin.prod (hTfin.prod hTfin)
  have hDcard : D.ncard ≤ φ.size * (φ.size + 2) ^ 2 * ((φ.size + 2) * (φ.size + 2)) := by
    have hG : (GammaPlus φ).ncard ≤ φ.size * (φ.size + 2) ^ 2 :=
      hGcard.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2))
    show (GammaPlus φ ×ˢ (T ×ˢ T)).ncard ≤ _
    rw [Set.ncard_prod, Set.ncard_prod]
    exact Nat.mul_le_mul hG (Nat.mul_le_mul hTcard hTcard)
  let S : Set (Formula (ν ⊕ Atom ν κ) κ) :=
    insert (Formula.all Var.x (Formula.all Var.y (hat φ))) (F '' D)
  have hSfin : S.Finite := (hDfin.image F).insert _
  have hScard : S.ncard ≤ 1 + φ.size * (φ.size + 2) ^ 2 * ((φ.size + 2) * (φ.size + 2)) := by
    have h1 : S.ncard ≤ (F '' D).ncard + 1 := Set.ncard_insert_le _ _
    have h2 : (F '' D).ncard ≤ D.ncard := Set.ncard_image_le hDfin
    omega
  have hsub : ∀ σ ∈ l, σ ∈ S := by
    intro σ hσ
    rcases (hl σ).1 hσ with rfl | ⟨γ, hγ, ρ, hρ, rfl⟩
    · exact Set.mem_insert _ _
    · refine Set.mem_insert_of_mem _ ⟨(γ, ρ .x, ρ .y), ⟨hγ, hT ρ hρ .x, hT ρ hρ .y⟩, ?_⟩
      show heart γ _ = heart γ ρ
      congr 1
      funext v
      cases v <;> rfl
  have hlen := Scott.length_le_ncard l hnd S hSfin hsub
  have hmem : ∀ σ ∈ l, σ.size ≤ 3 * φ.size + 21 := by
    intro σ hσ
    rcases (hl σ).1 hσ with rfl | ⟨γ, _, ρ, _, rfl⟩
    · have := Scott.size_hat φ
      simp only [Formula.size]
      omega
    · rw [Scott.size_heart]
      omega
  refine (FormulaFacts.size_bigAnd_le l _ hmem).trans ?_
  rw [Nat.add_comm (3 * φ.size + 21) 1]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (hlen.trans hScard)) 1

/-- Whether a term is a constant. -/
def Scott.isConst : Term κ → Bool
  | .const _ => true
  | .var _ => false

/-- Replacing a constant by a variable keeps the size of an atom. -/
theorem Scott.size_replAtom [DecidableEq κ] (c : κ) (u : Var) (γ : Atom ν κ) :
    (replAtom c u γ).size = γ.size := by
  cases γ <;> simp [replAtom, Atom.size]

/-- Replacing a constant by a variable does not increase the number of constants in a list
of terms. -/
theorem Scott.countP_repl_le [DecidableEq κ] (c : κ) (u : Var) (ts : List (Term κ)) :
    (ts.map (replTerm c u)).countP Scott.isConst ≤ ts.countP Scott.isConst := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    cases t with
    | var v => simpa [replTerm, Scott.isConst, List.countP_cons] using ih
    | const d =>
      by_cases hd : d = c
      · simp only [List.map_cons, replTerm, hd, if_true, List.countP_cons, Scott.isConst]
        simp only [Bool.false_eq_true, if_false]
        omega
      · simp only [List.map_cons, replTerm, hd, if_false, List.countP_cons, Scott.isConst]
        simp only [if_true]
        omega

/-- Replacing a constant that occurs by a variable decreases the number of constants in a
list of terms. -/
theorem Scott.countP_repl_lt [DecidableEq κ] (c : κ) (u : Var) (ts : List (Term κ))
    (h : Term.const c ∈ ts) :
    (ts.map (replTerm c u)).countP Scott.isConst < ts.countP Scott.isConst := by
  induction ts with
  | nil => simp at h
  | cons t ts ih =>
    rcases List.mem_cons.1 h with rfl | h'
    · have hle := Scott.countP_repl_le c u ts
      simp only [List.map_cons, replTerm, if_true, List.countP_cons, Scott.isConst]
      simp only [Bool.false_eq_true, if_false]
      omega
    · have hlt := ih h'
      have hle : (if Scott.isConst (replTerm c u t) = true then 1 else 0) ≤
          (if Scott.isConst t = true then 1 else 0) := by
        cases t with
        | var v => simp [replTerm, Scott.isConst]
        | const d =>
          by_cases hd : d = c
          · simp [replTerm, hd, Scott.isConst]
          · simp [replTerm, hd, Scott.isConst]
      simp only [List.map_cons, List.countP_cons]
      omega

/-- The outcome of eliminating the constants from an atom is larger than the atom by at
most five for every occurrence of a constant. -/
theorem Scott.size_elimAtom [DecidableEq κ] (γ : Atom ν κ) (ψ : Formula (ν ⊕ κ) κ)
    (h : ElimAtom γ ψ) : ψ.size ≤ γ.size + 5 * γ.terms.countP Scott.isConst := by
  induction h with
  | done γ h =>
    have hs : (Lax238815.ConstantElimination.oldAtom γ).size = γ.size := by
      cases γ <;> rfl
    simp only [Formula.size, hs]
    omega
  | step γ c u ψ hc _ _ ih =>
    have hmem : Term.const c ∈ γ.terms := by
      obtain ⟨t, ht, hct⟩ := hc
      cases t with
      | var v => simp [Term.consts] at hct
      | const d =>
        simp only [Term.consts, Set.mem_singleton_iff] at hct
        rw [hct]
        exact ht
    have hlt := Scott.countP_repl_lt c u γ.terms hmem
    rw [FormulaFacts.terms_replAtom, Scott.size_replAtom] at ih
    have hm : (mark c u : Formula (ν ⊕ κ) κ).size = 2 := by
      simp [mark, Formula.rel, Formula.size, Atom.size]
    simp only [Formula.size, hm]
    omega

/-- Eliminating the constants makes a formula at most six times as large. -/
theorem Scott.size_elim [DecidableEq κ] (φ : Formula ν κ) (φ' : Formula (ν ⊕ κ) κ)
    (h : Elim φ φ') : φ'.size ≤ 6 * φ.size := by
  induction h with
  | verum => simp [Formula.size]
  | atom γ ψ h =>
    have h1 := Scott.size_elimAtom γ ψ h
    have h2 : γ.terms.countP Scott.isConst ≤ γ.terms.length := List.countP_le_length
    have h3 : γ.terms.length ≤ γ.size := by
      cases γ <;> simp [Atom.terms, Atom.size]
    simp only [Formula.size]
    omega
  | neg _ _ _ ih => simp only [Formula.size]; omega
  | and _ _ _ _ _ _ ih₁ ih₂ => simp only [Formula.size]; omega
  | or _ _ _ _ _ _ ih₁ ih₂ => simp only [Formula.size]; omega
  | ex _ _ _ _ ih => simp only [Formula.size]; omega
  | all _ _ _ _ ih => simp only [Formula.size]; omega
  | exGe _ _ _ _ _ ih => simp only [Formula.size]; omega

/-- The conjuncts added at the end of Step 3 have size at most `14`. -/
theorem Scott.size_added (φ : Formula ν κ) (σ : Formula (ν ⊕ κ) κ) (hσ : σ ∈ Added φ) :
    σ.size ≤ 14 := by
  rcases hσ with ⟨c, _, rfl | rfl⟩ | ⟨c, _, d, _, _, rfl⟩ <;>
    simp [someMark, oneMark, apartMarks, mark, Formula.imp, Formula.rel, Formula.eq,
      Formula.size, Atom.size]

/-- The conjuncts added at the end of Step 3 are finitely many: at most two for every
constant and one for every pair of constants. -/
theorem Scott.added_finite_card (φ : Formula ν κ) :
    (Added φ).Finite ∧ (Added φ).ncard ≤ 2 * φ.size + φ.size * φ.size := by
  obtain ⟨hCfin, hCcard⟩ := Scott.consts_finite_card φ
  let U : Set (Formula (ν ⊕ κ) κ) :=
    (someMark '' φ.consts ∪ oneMark '' φ.consts) ∪
      (fun p : κ × κ => apartMarks p.1 p.2) '' (φ.consts ×ˢ φ.consts)
  have hUfin : U.Finite :=
    ((hCfin.image _).union (hCfin.image _)).union ((hCfin.prod hCfin).image _)
  have hsub : Added φ ⊆ U := by
    rintro σ (⟨c, hc, rfl | rfl⟩ | ⟨c, hc, d, hd, _, rfl⟩)
    · exact Or.inl (Or.inl ⟨c, hc, rfl⟩)
    · exact Or.inl (Or.inr ⟨c, hc, rfl⟩)
    · exact Or.inr ⟨(c, d), ⟨hc, hd⟩, rfl⟩
  refine ⟨hUfin.subset hsub, (Set.ncard_le_ncard hsub hUfin).trans ?_⟩
  have h1 : U.ncard ≤ (someMark (ν := ν) '' φ.consts ∪ oneMark '' φ.consts).ncard +
      ((fun p : κ × κ => apartMarks (ν := ν) p.1 p.2) '' (φ.consts ×ˢ φ.consts)).ncard :=
    Set.ncard_union_le _ _
  have h2 : (someMark (ν := ν) '' φ.consts ∪ oneMark '' φ.consts).ncard ≤
      (someMark (ν := ν) '' φ.consts).ncard + (oneMark (ν := ν) '' φ.consts).ncard :=
    Set.ncard_union_le _ _
  have h3 : (someMark (ν := ν) '' φ.consts).ncard ≤ φ.consts.ncard :=
    Set.ncard_image_le hCfin
  have h4 : (oneMark (ν := ν) '' φ.consts).ncard ≤ φ.consts.ncard :=
    Set.ncard_image_le hCfin
  have h5 : ((fun p : κ × κ => apartMarks (ν := ν) p.1 p.2) ''
      (φ.consts ×ˢ φ.consts)).ncard ≤ (φ.consts ×ˢ φ.consts).ncard :=
    Set.ncard_image_le (hCfin.prod hCfin)
  have h6 : (φ.consts ×ˢ φ.consts).ncard = φ.consts.ncard * φ.consts.ncard :=
    Set.ncard_prod
  have h7 : φ.consts.ncard * φ.consts.ncard ≤ φ.size * φ.size :=
    Nat.mul_le_mul hCcard hCcard
  omega

/-- The size of an output of Step 3. -/
theorem Scott.const_size [DecidableEq κ] (φ : Formula ν κ) (φ₃ : Formula (ν ⊕ κ) κ)
    (h₃ : Scott.ConstOutput φ φ₃) :
    φ₃.size ≤ 1 + (1 + (2 * φ.size + φ.size * φ.size)) * (1 + (6 * φ.size + 14)) := by
  obtain ⟨φ', helim, l, hnd, hl, rfl⟩ := h₃
  obtain ⟨hAfin, hAcard⟩ := Scott.added_finite_card φ
  have hSfin : (insert φ' (Added φ)).Finite := hAfin.insert _
  have hScard : (insert φ' (Added φ)).ncard ≤ 1 + (2 * φ.size + φ.size * φ.size) := by
    have h1 : (insert φ' (Added φ)).ncard ≤ (Added φ).ncard + 1 := Set.ncard_insert_le _ _
    omega
  have hsub : ∀ σ ∈ l, σ ∈ insert φ' (Added φ) := fun σ hσ => by
    rcases (hl σ).1 hσ with rfl | h
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ h
  have hlen := Scott.length_le_ncard l hnd _ hSfin hsub
  have hmem : ∀ σ ∈ l, σ.size ≤ 6 * φ.size + 14 := fun σ hσ => by
    rcases (hl σ).1 hσ with rfl | h
    · have := Scott.size_elim φ σ helim
      omega
    · have := Scott.size_added φ σ h
      omega
  refine (FormulaFacts.size_bigAnd_le l _ hmem).trans ?_
  rw [Nat.add_comm (6 * φ.size + 14) 1]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (hlen.trans hScard)) 1

/-- Reading `∀` as `¬∃¬` makes a formula at most twice as large. -/
theorem Scott.size_start (φ : Formula ν κ) : (start φ).size ≤ 2 * φ.size := by
  have ha : ∀ a : Atom ν κ, (Lax238815.QuantifierElimination.oldAtom a).size = a.size :=
    fun a => by cases a <;> rfl
  induction φ with
  | verum => simp [start, Formula.size]
  | atom a => simp only [start, Formula.size, ha]; omega
  | neg φ ih => simp only [start, Formula.size]; omega
  | and φ ψ ih₁ ih₂ => simp only [start, Formula.size]; omega
  | or φ ψ ih₁ ih₂ => simp only [start, Formula.size]; omega
  | ex v φ ih => simp only [start, Formula.size]; omega
  | all v φ ih => simp only [start, Formula.size]; omega
  | exGe n v φ ih => simp only [start, Formula.size]; omega

/-- The size of the atom `P_θ(u)`. -/
theorem Scott.size_fresh (v : Var) (η : Formula (Name ν κ) κ) :
    (Lax238815.QuantifierElimination.fresh v η).size = 2 := by
  simp [Lax238815.QuantifierElimination.fresh, Formula.rel, Formula.size, Atom.size]

/-- Replacing `∃v η` by `P_θ(u)` makes a formula smaller by the size of `η`. -/
theorem Scott.size_replace (v : Var) (η ψ ψ' : Formula (Name ν κ) κ)
    (h : Replace (.ex v η) (Lax238815.QuantifierElimination.fresh v η) ψ ψ') :
    ψ'.size + η.size = ψ.size := by
  induction h with
  | here => simp only [Formula.size, Scott.size_fresh]
  | neg _ _ _ ih => simp only [Formula.size]; omega
  | andLeft _ _ _ _ ih => simp only [Formula.size]; omega
  | andRight _ _ _ _ ih => simp only [Formula.size]; omega
  | orLeft _ _ _ _ ih => simp only [Formula.size]; omega
  | orRight _ _ _ _ ih => simp only [Formula.size]; omega
  | ex _ _ _ _ ih => simp only [Formula.size]; omega

/-- Along the replacements of Step 4, the quantifier-free formula reached and the number of
sentences set aside together are at most as large as the formula at the start, and so is
every `η` of a sentence set aside. -/
theorem Scott.size_run (ψ φ₀ : Formula (Name ν κ) κ) (l : List (Var × Formula (Name ν κ) κ))
    (h : Run ψ φ₀ l) : φ₀.size + l.length ≤ ψ.size ∧ ∀ p ∈ l, p.2.size ≤ ψ.size := by
  induction h with
  | done ψ _ => simp
  | step ψ ψ' φ₀ v η l _ hrep _ ih =>
    have h1 := Scott.size_replace v η ψ ψ' hrep
    have h2 := FormulaFacts.one_le_size η
    refine ⟨by simp only [List.length_cons]; omega, fun p hp => ?_⟩
    rcases List.mem_cons.1 hp with rfl | hp
    · show η.size ≤ ψ.size
      omega
    · have := ih.2 p hp
      omega

/-- Swapping the variables keeps the size. -/
theorem Scott.size_swap {μ : Type} (ξ : Formula μ κ) : (swap ξ).size = ξ.size := by
  have ha : ∀ a : Atom μ κ, (swapAtom a).size = a.size := fun a => by
    cases a <;> simp [swapAtom, Atom.size]
  induction ξ <;> simp [swap, Formula.size, *]

/-- Renaming the variables keeps the size. -/
theorem Scott.size_rename {μ : Type} (v : Var) (ξ : Formula μ κ) :
    (rename v ξ).size = ξ.size := by
  cases v
  · exact Scott.size_swap ξ
  · rfl

/-- Replacing `y` by `x` keeps the size. -/
theorem Scott.size_diag {μ : Type} (ξ : Formula μ κ) : (diag ξ).size = ξ.size := by
  have ha : ∀ a : Atom μ κ, (diagAtom a).size = a.size := fun a => by
    cases a <;> simp [diagAtom, Atom.size]
  induction ξ <;> simp [diag, Formula.size, *]

/-- The size of the universal half of a sentence set aside. -/
theorem Scott.size_univHalf (p : Var × Formula (Name ν κ) κ) :
    (univHalf p).size = p.2.size + 4 := by
  simp only [univHalf, Scott.size_rename, Formula.imp, Formula.size, Scott.size_fresh]
  omega

/-- The size of the existential half of a sentence set aside. -/
theorem Scott.size_exHalf (p : Var × Formula (Name ν κ) κ) :
    (exHalf p).size = p.2.size + 4 := by
  simp only [exHalf, Scott.size_rename, Formula.imp, Formula.size, Scott.size_fresh]
  omega

/-- The size of a sentence in Scott normal form whose existential conjuncts have size at
most `M`. -/
theorem Scott.size_scott_le {μ : Type} {m : ℕ} (χ : Formula μ κ) (χs : Fin m → Formula μ κ)
    (M : ℕ) (h : ∀ i, (χs i).size ≤ M) :
    (scott χ χs).size ≤ 5 + χ.size + (1 + m * (1 + (M + 9))) := by
  have hb := FormulaFacts.size_bigAnd_le
    (List.ofFn fun i => Formula.all Var.x (Formula.ex Var.y
      (Formula.and (Formula.neg (Formula.eq Term.x Term.y)) (χs i)))) (M + 9) (by
      intro σ hσ
      obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hσ
      have := h i
      simp only [Formula.size, Formula.eq, Atom.size]
      omega)
  rw [List.length_ofFn, Nat.add_comm (M + 9) 1] at hb
  simp only [scott, Formula.size]
  omega

/-- The size of an output of Step 4. -/
theorem Scott.quant_size (φ : Formula ν κ) (φ₄ : Formula (Name ν κ) κ)
    (h₄ : Scott.QuantOutput φ φ₄) :
    φ₄.size ≤ 5 + (1 + (2 * φ.size + 1) * (1 + (2 * φ.size + 4))) +
      (1 + (2 * φ.size + 1) * (1 + (2 * (2 * φ.size) + 9 + 9))) := by
  obtain ⟨φ₀, l, hrun, rfl⟩ := h₄
  obtain ⟨hlen, hη⟩ := Scott.size_run _ _ _ hrun
  have hS := Scott.size_start φ
  have hL : l.length ≤ 2 * φ.size := by omega
  have hη' : ∀ p ∈ l, p.2.size ≤ 2 * φ.size := fun p hp => (hη p hp).trans hS
  have hchi : (chi φ₀ l).size ≤ 1 + (2 * φ.size + 1) * (1 + (2 * φ.size + 4)) := by
    have hb := FormulaFacts.size_bigAnd_le (φ₀ :: l.map univHalf) (2 * φ.size + 4) (by
      intro σ hσ
      rcases List.mem_cons.1 hσ with rfl | hσ
      · omega
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hσ
        rw [Scott.size_univHalf]
        have := hη' p hp
        omega)
    rw [List.length_cons, List.length_map, Nat.add_comm (2 * φ.size + 4) 1] at hb
    refine hb.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ ?_) 1)
    omega
  have hchis : ∀ i, (chis l i).size ≤ 2 * (2 * φ.size) + 9 := by
    intro i
    unfold chis
    split_ifs with hi
    · have := hη' _ (List.getElem_mem hi)
      simp only [distinct, Formula.size, Scott.size_diag, Scott.size_exHalf]
      omega
    · simp only [Formula.size]
      omega
  refine (Scott.size_scott_le (chi φ₀ l) (chis l) _ hchis).trans ?_
  have hm : (l.length + 1) * (1 + (2 * (2 * φ.size) + 9 + 9)) ≤
      (2 * φ.size + 1) * (1 + (2 * (2 * φ.size) + 9 + 9)) :=
    Nat.mul_le_mul_right _ (by omega)
  omega

namespace Scott

/-!
## The procedure of `Scott.step1` on codes

The procedure works on the tokens of the code of the input sentence and on guessed tokens:
the guessed truth values of the predicate names, then the token `neg`, then a guessed table of
representatives. Its parts, in the order of the procedure of the paper:

* *The one-element check*: the one-element ordered structure in which the predicate names
  hold as guessed (`oneStruct`, `oneModel_iff`), its evaluation on tokens (`evalB`,
  `evalB_tokens`, `pt_evalB`) and the guessed truth values of the atoms (`oneGuess`,
  `mOf_oneGuess`).
* *Step 1*: the table of representatives read from the guessed tokens and the replacement of
  the constants on tokens (`clean`, `renW` of `StepsOnTokens`), in `steps_tokens`.
* *Steps 2 and 3, with lists without repetitions*: the conjunctions of `Scott.IsConj` are of
  lists without repetitions, so every conjunct is written once (`ddL`, `ddU`, `stepsD`,
  `stepsD_tokens`, `pt_stepsD`); this rests on Step 3 and the numbering being injective on
  formulas (`elimF_inj`, `number_inj`). The outputs `phi2D` and `phi3D` are those of
  Steps 2 and 3 (`arity_phi2D`, `const_phi3D`).
* *Step 4*: the replacement of the subformulas `∃v η` on formulas (`qe`, `run_start`), the
  numbering of the names of its output (`fS`, `fS_injOn`, `step4_formula`), and the same step
  on tokens, by a stack machine over the reversed lexemes (`qStep`, `step4W`,
  `step4W_tokens`, `pt_step4W`).
* *The assembly*: Steps 2 to 4 (`steps_core`), Steps 1 to 4 (`steps_tokens`), and the
  procedure, the one-element check and then the four steps (`runS`, `pt_runS`,
  `step1_proc`).

The folds over the pieces of a word with every state cut to a budget (`foldP`, `pt_foldP`,
`foldP_eq`) come first: the evaluation, the removal of repeated conjuncts and Step 4 on tokens
are such folds.
-/

open Polynomial Lax238815Proofs.PolyTimeBasics Lax238815Proofs.PolyTimeClosure
open Lax238815Proofs.PolyTimeIteration Lax238815Proofs.StepsOnTokens
open Lax238815Proofs.FormulaFacts (atomList length_flatMap_le mem_atoms_bigAnd mem_atoms_hat)

attribute [local instance] StepsOnTokens.tokFintype CodeFacts.tokenDecEq

/-! ### Folds that stay within a budget -/

/-- One round of a fold over pieces: the next piece is removed from the rest of the input, and
the step is applied to it and to the state, cut to the length of the budget word. -/
def roundP {Γ Ξ : Type} (p : Γ → Bool) (U : List Γ → List Ξ → List Ξ) (b : List Unit)
    (st : List (Γ ⊕ Ξ)) : List (Γ ⊕ Ξ) :=
  (afterSep p (lefts st)).map Sum.inl ++
    ((U (beforeSep p (lefts st)) (rights st)).take b.length).map Sum.inr

/-- A fold over the pieces of a word, every state cut to a given length. -/
def foldP {Γ Ξ : Type} (p : Γ → Bool) (U : List Γ → List Ξ → List Ξ) (m : ℕ) (w : List Γ)
    (s : List Ξ) : List Ξ :=
  (w.splitOnP p).foldl (fun s u => (U u s).take m) s

/-- Running the rounds of `roundP` as often as there are pieces computes the fold `foldP`. -/
theorem foldl_roundP {Γ Ξ : Type} (p : Γ → Bool) (U : List Γ → List Ξ → List Ξ)
    (b : List Unit) (c : List Unit) (w : List Γ) (s : List Ξ)
    (hc : c.length = (w.filter p).length + 1) :
    rights (c.foldl (fun acc _ => roundP p U b acc) (w.map Sum.inl ++ s.map Sum.inr)) =
      foldP p U b.length w s := by
  induction c generalizing w s with
  | nil => simp at hc
  | cons u c ih =>
      have e : roundP p U b (w.map Sum.inl ++ s.map Sum.inr) = (afterSep p w).map Sum.inl ++
          ((U (beforeSep p w) s).take b.length).map Sum.inr := by
        simp [roundP]
      rw [List.foldl_cons, e, foldP, splitOnP_eq_cons p w]
      cases hw : w.any p
      · have hnil : w.filter p = [] := by
          rw [List.filter_eq_nil_iff]
          intro a ha
          have := List.any_eq_false.1 hw a ha
          simpa using this
        have hc' : c = [] := by
          rw [hnil] at hc
          exact List.eq_nil_of_length_eq_zero (by simpa using hc)
        subst hc'
        simp only [List.foldl_nil, rights_append, rights_map_inl,
          rights_map_inr, List.nil_append]
        simp
      · have hc' : c.length = ((afterSep p w).filter p).length + 1 := by
          have := length_filter_afterSep p w hw
          simp only [List.length_cons] at hc
          omega
        rw [ih (afterSep p w) _ hc']
        simp [foldP]

/-- A fold over pieces with a polynomial budget is computable in polynomial time. -/
theorem pt_foldP {Ω Γ Ξ : Type} [Fintype Γ] [Fintype Ξ] (p : Γ → Bool)
    {U : List Γ → List Ξ → List Ξ}
    (hU : PolyTime (fun z : List (Γ ⊕ Ξ) => U (lefts z) (rights z)))
    {X : List Ω → List Γ} (hX : PolyTime X) {I : List Ω → List Ξ} (hI : PolyTime I)
    (B : Polynomial ℕ) :
    PolyTime (fun w => foldP p U (B.eval w.length) (X w) (I w)) := by
  have := finite_of_polyTime hX
  have := Fintype.ofFinite Ω
  obtain ⟨px, hpx⟩ := polyTime_length_le hX
  obtain ⟨pi, hpi⟩ := polyTime_length_le hI
  have hctr : PolyTime (fun w => () :: ((X w).filter p).map (fun _ => ())) :=
    polyTime_cons () (polyTime_comp (polyTime_comp hX (polyTime_filter p)) (polyTime_map _))
  have hb : PolyTime (fun w : List Ω => List.replicate (B.eval w.length) ()) :=
    polyTime_replicate_eval_unit B
  have hstep : ∀ a : Unit, PolyTime (fun u : List (Unit ⊕ (Γ ⊕ Ξ)) =>
      (fun (_ : Unit) (b : List Unit) (st : List (Γ ⊕ Ξ)) => roundP p U b st) a (lefts u)
        (rights u)) := by
    intro _
    have hlr : PolyTime (fun u : List (Unit ⊕ (Γ ⊕ Ξ)) => lefts (rights u)) :=
      polyTime_comp polyTime_rights polyTime_lefts
    have hrr : PolyTime (fun u : List (Unit ⊕ (Γ ⊕ Ξ)) => rights (rights u)) :=
      polyTime_comp polyTime_rights polyTime_rights
    have h1 : PolyTime (fun u : List (Unit ⊕ (Γ ⊕ Ξ)) =>
        (afterSep p (lefts (rights u))).map Sum.inl) :=
      polyTime_comp (polyTime_comp (g := afterSep p) hlr (polyTime_afterSep p))
        (polyTime_map (Sum.inl : Γ → Γ ⊕ Ξ))
    have hz : PolyTime (fun u : List (Unit ⊕ (Γ ⊕ Ξ)) =>
        (beforeSep p (lefts (rights u))).map Sum.inl ++ (rights (rights u)).map Sum.inr) :=
      polyTime_tagged (polyTime_comp (g := beforeSep p) hlr (polyTime_beforeSep p)) hrr
    have h2 : PolyTime (fun u : List (Unit ⊕ (Γ ⊕ Ξ)) =>
        U (beforeSep p (lefts (rights u))) (rights (rights u))) :=
      polyTime_of_eq (polyTime_comp hz hU) fun u => by simp
    have h3 := polyTime_take_length h2 polyTime_lefts
    exact polyTime_of_eq (polyTime_append h1 (polyTime_comp h3 (polyTime_map Sum.inr)))
      fun u => rfl
  refine polyTime_of_eq (polyTime_comp (polyTime_foldl_param (Θ := Unit) hstep hctr hb
    (polyTime_tagged hX hI) (q := px + pi + B) fun w k _ => ?_) polyTime_rights) fun w => ?_
  · have key : ∀ (l : List Unit) (t : List Γ) (s : List Ξ),
        (l.foldl (fun acc a => (fun (_ : Unit) (b : List Unit) (st : List (Γ ⊕ Ξ)) =>
          roundP p U b st) a (List.replicate (B.eval w.length) ()) acc)
          (t.map Sum.inl ++ s.map Sum.inr)).length ≤ t.length + max s.length (B.eval w.length)
        := by
      intro l
      induction l with
      | nil => intro t s; simp
      | cons a l ih =>
          intro t s
          simp only [List.foldl_cons, roundP, lefts_append, lefts_map_inl, lefts_map_inr,
            List.append_nil, rights_append, rights_map_inl, rights_map_inr, List.nil_append]
          refine (ih _ _).trans ?_
          have h1 := length_afterSep_le p t
          simp only [List.length_take, List.length_replicate]
          omega
    refine (key _ _ _).trans ?_
    simp only [eval_add]
    have := hpx w
    have := hpi w
    omega
  · rw [Function.comp_apply, foldl_roundP p U _ _ _ _ (by simp), List.length_replicate]

/-- If the states of a fold stay within the budget, cutting them changes nothing. -/
theorem foldl_take_eq {α Ξ : Type} (U : α → List Ξ → List Ξ) (m : ℕ) (L : List α)
    (s : List Ξ) (h : ∀ k, (((L.take k).foldl (fun s u => U u s) s)).length ≤ m)
    (hs : s.length ≤ m) :
    L.foldl (fun s u => (U u s).take m) s = L.foldl (fun s u => U u s) s := by
  induction L generalizing s with
  | nil => rfl
  | cons u L ih =>
      have h1 : (U u s).length ≤ m := by simpa using h 1
      simp only [List.foldl_cons, List.take_of_length_le h1]
      exact ih _ (fun k => by simpa using h (k + 1)) h1

/-- All states met by a fold stay within the length `M`. -/
def Within {α β : Type} (F : List β → α → List β) (L : List α) (x : List β) (M : ℕ) : Prop :=
  ∀ k, ((L.take k).foldl F x).length ≤ M

/-- Folds within a budget compose. -/
theorem within_append {α β : Type} {F : List β → α → List β} {L₁ L₂ : List α} {x : List β}
    {M : ℕ} (h₁ : Within F L₁ x M) (h₂ : Within F L₂ (L₁.foldl F x) M) :
    Within F (L₁ ++ L₂) x M := by
  intro k
  rw [List.take_append, List.foldl_append]
  by_cases hk : k ≤ L₁.length
  · rw [show k - L₁.length = 0 by omega, List.take_zero, List.foldl_nil]
    exact h₁ k
  · rw [List.take_of_length_le (by omega)]
    exact h₂ _

/-- A single step within the budget. -/
theorem within_single {α β : Type} {F : List β → α → List β} {a : α} {x : List β} {M : ℕ}
    (h₀ : x.length ≤ M) (h₁ : (F x a).length ≤ M) : Within F [a] x M := by
  intro k
  cases k with
  | zero => simpa using h₀
  | succ k => simpa using h₁

/-- The fold over pieces with a budget is the plain fold if all states stay within it. -/
theorem foldP_eq {Γ Ξ : Type} (p : Γ → Bool) (U : List Γ → List Ξ → List Ξ) (M : ℕ)
    (w : List Γ) (s : List Ξ) (h : Within (fun s u => U u s) (w.splitOnP p) s M) :
    foldP p U M w s = (w.splitOnP p).foldl (fun s u => U u s) s :=
  foldl_take_eq U M _ s h (by simpa using h 0)

/-! ### The one-element structures -/

/-- The truth value of an atom in the one-element ordered structure in which the predicate
names hold as `m` says, for each name and arity. -/
def atomOne (m : ℕ → ℕ → Bool) : Atom ℕ ℕ → Bool
  | .eq _ _ => true
  | .ord (.le _) _ _ => true
  | .ord (.succ _) _ _ => false
  | .rel P ts => m P ts.length

/-- The truth value of a formula in the one-element ordered structure given by `m`. -/
def evalOne (m : ℕ → ℕ → Bool) : Formula ℕ ℕ → Bool
  | .verum => true
  | .atom a => atomOne m a
  | .neg φ => !evalOne m φ
  | .and φ ψ => evalOne m φ && evalOne m ψ
  | .or φ ψ => evalOne m φ || evalOne m ψ
  | .ex _ φ => evalOne m φ
  | .all _ φ => evalOne m φ
  | .exGe _ _ φ => evalOne m φ

/-- The one-element ordered structure given by `m`. -/
def oneStruct (m : ℕ → ℕ → Bool) : Struct ℕ ℕ Unit where
  rel P l := m P l.length = true
  const _ := ()
  ord o _ _ := match o with
    | .le _ => True
    | .succ _ => False

/-- The one-element structure given by `m` is ordered. -/
theorem oneStruct_ordered (O : Set OrdSym) (m : ℕ → ℕ → Bool) : Ordered O (oneStruct m) := by
  have hlin : IsLinOrd (fun _ _ : Unit => True) :=
    ⟨fun _ => trivial, fun a b _ _ => Subsingleton.elim a b, fun _ _ _ _ _ => trivial,
      fun _ _ => Or.inl trivial⟩
  refine ⟨fun i _ => hlin, fun i _ => ⟨fun _ _ => True, hlin, ?_, fun _ => rfl⟩⟩
  funext a b
  simp [oneStruct, succOf, strict]

/-- A formula without counting quantifiers holds in the structure given by `m` exactly when
`evalOne m` says so. -/
theorem sat_oneStruct (m : ℕ → ℕ → Bool) (φ : Formula ℕ ℕ) (hφ : φ.CountingFree)
    (g : Var → Unit) : (oneStruct m).Sat g φ ↔ evalOne m φ = true := by
  induction φ generalizing g with
  | verum => simp [Struct.Sat, evalOne]
  | atom a =>
      cases a with
      | eq s t => simp [Struct.Sat, Struct.HoldsAtom, evalOne, atomOne]
      | ord o s t =>
          cases o <;> simp [Struct.Sat, Struct.HoldsAtom, evalOne, atomOne, oneStruct]
      | rel P ts => simp [Struct.Sat, Struct.HoldsAtom, evalOne, atomOne, oneStruct]
  | neg φ ih => simp [Struct.Sat, evalOne, ih hφ]
  | and φ ψ ih₁ ih₂ => simp [Struct.Sat, evalOne, ih₁ hφ.1, ih₂ hφ.2]
  | or φ ψ ih₁ ih₂ => simp [Struct.Sat, evalOne, ih₁ hφ.1, ih₂ hφ.2]
  | ex v φ ih => simp [Struct.Sat, evalOne, ih hφ]
  | all v φ ih => simp [Struct.Sat, evalOne, ih hφ]
  | exGe n v φ _ih => exact hφ.elim

/-- In a one-element ordered structure, a formula without counting quantifiers whose
distinguished symbols are in `O` holds as `evalOne` says for the truth values of its
predicates. -/
theorem sat_one {A : Type} (O : Set OrdSym) (𝔄 : Struct ℕ ℕ A) (hO : Ordered O 𝔄)
    (a₀ : A) (h1 : ∀ a : A, a = a₀) (m : ℕ → ℕ → Bool)
    (hm : ∀ P n, m P n = true ↔ 𝔄.rel P (List.replicate n a₀)) (φ : Formula ℕ ℕ)
    (hφ : φ.CountingFree) (hs : ∀ o s t, Atom.ord o s t ∈ φ.atoms → o ∈ O) (g : Var → A) :
    𝔄.Sat g φ ↔ evalOne m φ = true := by
  induction φ generalizing g with
  | verum => simp [Struct.Sat, evalOne]
  | atom a =>
      cases a with
      | eq s t =>
          simp only [Struct.Sat, Struct.HoldsAtom, evalOne, atomOne, iff_true]
          rw [h1 (𝔄.val g s), h1 (𝔄.val g t)]
      | ord o s t =>
          have ho := hs o s t rfl
          cases o with
          | le i =>
              simp only [Struct.Sat, Struct.HoldsAtom, evalOne, atomOne, iff_true]
              rw [h1 (𝔄.val g s), h1 (𝔄.val g t)]
              exact (hO.1 i ho).refl a₀
          | succ i =>
              simp only [Struct.Sat, Struct.HoldsAtom, evalOne, atomOne, iff_false,
                Bool.false_eq_true]
              obtain ⟨le, hle, he, _⟩ := hO.2 i ho
              rw [he, h1 (𝔄.val g s), h1 (𝔄.val g t)]
              intro h
              exact h.1.2 (hle.refl a₀)
      | rel P ts =>
          have hl : ts.map (𝔄.val g) = List.replicate ts.length a₀ := by
            rw [List.eq_replicate_iff]
            exact ⟨by simp, fun b _ => h1 b⟩
          simp [Struct.Sat, Struct.HoldsAtom, evalOne, atomOne, hl, hm]
  | neg φ ih => simp [Struct.Sat, evalOne, ih hφ hs]
  | and φ ψ ih₁ ih₂ =>
      simp [Struct.Sat, evalOne, ih₁ hφ.1 (fun o s t h => hs o s t (Or.inl h)),
        ih₂ hφ.2 (fun o s t h => hs o s t (Or.inr h))]
  | or φ ψ ih₁ ih₂ =>
      simp [Struct.Sat, evalOne, ih₁ hφ.1 (fun o s t h => hs o s t (Or.inl h)),
        ih₂ hφ.2 (fun o s t h => hs o s t (Or.inr h))]
  | ex v φ ih =>
      simp only [Struct.Sat, evalOne, ih hφ hs]
      exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨a₀, h⟩⟩
  | all v φ ih =>
      simp only [Struct.Sat, evalOne, ih hφ hs]
      exact ⟨fun h => h a₀, fun h _ => h⟩
  | exGe n v φ _ih => exact hφ.elim

/-- A sentence of `FO²[O]` has a one-element ordered model exactly when it is true in the
one-element structure given by some `m`. -/
theorem oneModel_iff (O : Set OrdSym) (φ : Formula ℕ ℕ)
    (hφ : φ ∈ (FO2 O : Set (Formula ℕ ℕ))) :
    Scott.OneModel O φ ↔ ∃ m : ℕ → ℕ → Bool, evalOne m φ = true := by
  constructor
  · rintro ⟨A, _, hA, 𝔄, hO, hmod⟩
    obtain ⟨a₀, h1⟩ : ∃ a₀ : A, ∀ a, a = a₀ := by
      obtain ⟨a₀⟩ : Nonempty A := Finite.card_pos_iff.1 (by omega)
      have : Subsingleton A := (Finite.card_le_one_iff_subsingleton).1 (by omega)
      exact ⟨a₀, fun a => Subsingleton.elim a a₀⟩
    classical
    exact ⟨_, (sat_one O 𝔄 hO a₀ h1 (fun P n => decide (𝔄.rel P (List.replicate n a₀)))
      (fun P n => by simp) φ hφ.2 (fun o s t h => hφ.1.2 ⟨s, t, h⟩)
      (fun _ => a₀)).1 (hmod _)⟩
  · rintro ⟨m, hm⟩
    exact ⟨Unit, inferInstance, by simp, oneStruct m, oneStruct_ordered O m,
      fun g => (sat_oneStruct m φ hφ.2 g).2 hm⟩

/-! ### Splitting reversed lexed tokens -/

/-- A piece without separators in front of a word joins the first piece of the word. -/
theorem splitOnP_append_noSep {Γ : Type} (p : Γ → Bool) (u W : List Γ)
    (hu : ∀ x ∈ u, p x = false) :
    (u ++ W).splitOnP p = (W.splitOnP p).modifyHead (u ++ ·) := by
  induction u with
  | nil =>
      cases h : W.splitOnP p with
      | nil => exact absurd h (List.splitOnP_ne_nil p W)
      | cons a l => simpa using h
  | cons x u ih =>
      rw [List.cons_append, List.splitOnP_cons_eq_if_modifyHead, if_neg (by simp [hu x (by simp)]),
        ih (fun y hy => hu y (by simp [hy]))]
      cases W.splitOnP p with
      | nil => simp
      | cons a l => simp

/-- Pieces, each after a separator, split into an empty piece and these pieces. -/
theorem splitOnP_flatMap_cons {Γ : Type} (p : Γ → Bool) (s : Γ) (hs : p s = true)
    (K : List (List Γ)) (hK : ∀ u ∈ K, ∀ x ∈ u, p x = false) :
    (K.flatMap (fun u => s :: u)).splitOnP p = [] :: K := by
  induction K with
  | nil => simp
  | cons u K ih =>
      rw [List.flatMap_cons, List.cons_append, List.splitOnP_cons_eq_if_modifyHead, if_pos hs,
        splitOnP_append_noSep p u _ (hK u (by simp)), ih (fun v hv => hK v (by simp [hv]))]
      simp

/-- The reversed lexed tokens of a formula split into an empty piece and its lexemes,
reversed, in the reverse order. -/
theorem revLex_split (φ : Formula ℕ ℕ) :
    ((lex (tokens φ)).reverse).splitOnP isA =
      [] :: (lexemes φ).reverse.map List.reverse := by
  rw [lex, (lrun_formula φ).1, List.reverse_flatMap]
  have h : ((lexemes φ).reverse.flatMap (List.reverse ∘ fun u => u ++ [Sum.inr Mk.A])) =
      ((lexemes φ).reverse.map List.reverse).flatMap (fun u => Sum.inr Mk.A :: u) := by
    rw [List.flatMap_map]
    simp [Function.comp_def]
  rw [h]
  refine splitOnP_flatMap_cons isA _ rfl _ fun u hu x hx => ?_
  simp only [List.mem_map, List.mem_reverse] at hu
  obtain ⟨v, hv, rfl⟩ := hu
  exact isA_lexemes φ v hv x (List.mem_reverse.1 hx)

/-! ### The evaluation in a one-element structure, on tokens -/

/-- The operations of the evaluation, chosen by the first letter of a lexeme. -/
inductive EOp
  | push (b : Bool)
  | key
  | neg
  | and
  | or
  | skip
  deriving DecidableEq

/-- The operations of the evaluation form a finite type. -/
instance : Fintype EOp :=
  ⟨{.push true, .push false, .key, .neg, .and, .or, .skip}, by
    intro x; rcases x with b | _ | _ | _ | _ | _ <;> (try cases b) <;> simp⟩

/-- The operation for the first letter of a lexeme. -/
def eop : Option Sym → EOp
  | some (.inl .verum) => .push true
  | some (.inl .eq) => .push true
  | some (.inl .le) => .push true
  | some (.inl .succ) => .push false
  | some (.inl .rel) => .key
  | some (.inl .neg) => .neg
  | some (.inl .and) => .and
  | some (.inl .or) => .or
  | _ => .skip

/-- The key of a lexed atom `P(t₁, …, tₙ)`: its first piece and a digit `0` for every
marker `T`, so that it depends only on the name and the arity. -/
def keyK (l : List Sym) : List Token :=
  lefts (beforeSep isT l) ++ (l.filter isT).map (fun _ => Token.zero)

/-- The entries of the guess `Y` equal to the key `k`. -/
def hitsK (k Y : List Token) : List Unit :=
  (Y.splitOnP isAndT).flatMap (fun e => if decide (e = k) then [()] else [])

/-- The key `k` is an entry of the guess `Y`. -/
def memK (k Y : List Token) : Bool := (hitsK k Y).head?.isSome

/-- An operation on the stack of truth values, with the lexeme and the guess. -/
def evOp : EOp → List Sym → List Token → List Bool → List Bool
  | .push b, _, _, s => b :: s
  | .key, l, Y, s => memK (keyK l) Y :: s
  | .neg, _, _, s => (s.take 1).map not ++ s.drop 1
  | .and, _, _, s => (s.take 2).all id :: s.drop 2
  | .or, _, _, s => (s.take 2).any id :: s.drop 2
  | .skip, _, _, s => s

/-- One step of the evaluation at a reversed lexeme: the guess is kept in letters of the first
kind, the stack of truth values in letters of the second kind. -/
def evStep (u : List Sym) (st : List (Token ⊕ Bool)) : List (Token ⊕ Bool) :=
  (lefts st).map Sum.inl ++
    (evOp (eop u.reverse.head?) u.reverse (lefts st) (rights st)).map Sum.inr

/-- The truth values of the names given by the guess `Y`, for each name and arity. -/
def mOf (Y : List Token) (P n : ℕ) : Bool :=
  memK (Token.rel :: numTokens P ++ List.replicate (n + 2) Token.zero) Y

/-- The key of a lexed atom with a predicate name. -/
theorem keyK_atomLex (P : ℕ) (ts : List (Term ℕ)) :
    keyK (atomLex (.rel P ts)) = Token.rel :: numTokens P ++
      List.replicate (ts.length + 2) Token.zero := by
  have h1 : beforeSep isT (atomLex (.rel P ts)) = (Token.rel :: numTokens P).map Sum.inl := by
    simp only [atomLex, atomPieces, withMk, List.flatMap_cons, List.append_assoc]
    exact beforeSep_append_cons _ (by simp [isT]) rfl
  have h2 := cntT_atomLex (.rel P ts)
  rw [keyK, h1, lefts_map_inl]
  simp only [List.cons_append, List.cons.injEq, true_and, List.append_cancel_left_eq]
  rw [List.map_const', h2]
  simp [atomPieces]

/-- A formula has at least one lexeme. -/
theorem lexemes_ne (φ : Formula ℕ ℕ) : 1 ≤ (lexemes φ).length := by
  cases φ <;> simp [lexemes]

/-- One step of the evaluation at a lexeme of a formula. -/
theorem evStep_eq (l : List Sym) (Y : List Token) (s : List Bool) :
    evStep l.reverse (Y.map Sum.inl ++ s.map Sum.inr) =
      Y.map Sum.inl ++ (evOp (eop l.head?) l Y s).map Sum.inr := by
  simp [evStep]

/-- The evaluation on the lexemes of a formula without counting quantifiers pushes its truth
value in the structure given by the guess, and its states stay within the budget. -/
theorem ev_formula (Y : List Token) (φ : Formula ℕ ℕ) (hφ : φ.CountingFree) (s : List Bool)
    (M : ℕ) (hM : Y.length + s.length + (lexemes φ).length ≤ M) :
    Within (fun st u => evStep u st) ((lexemes φ).reverse.map List.reverse)
        (Y.map Sum.inl ++ s.map Sum.inr) M ∧
      ((lexemes φ).reverse.map List.reverse).foldl (fun st u => evStep u st)
        (Y.map Sum.inl ++ s.map Sum.inr) =
        Y.map Sum.inl ++ (evalOne (mOf Y) φ :: s).map Sum.inr := by
  have hlen : ∀ (s : List Bool), (Y.map Sum.inl ++ s.map Sum.inr :
      List (Token ⊕ Bool)).length = Y.length + s.length := fun s => by simp
  have one : ∀ (l : List Sym) (s s' : List Bool),
      evOp (eop l.head?) l Y s = s' → Y.length + s.length ≤ M → Y.length + s'.length ≤ M →
      Within (fun st u => evStep u st) [l.reverse] (Y.map Sum.inl ++ s.map Sum.inr) M ∧
        [l.reverse].foldl (fun st u => evStep u st) (Y.map Sum.inl ++ s.map Sum.inr) =
          Y.map Sum.inl ++ s'.map Sum.inr := by
    intro l s s' hb hM hM'
    refine ⟨within_single (by rw [hlen]; omega) ?_, ?_⟩
    · rw [evStep_eq, hb, hlen]; omega
    · simp only [List.foldl_cons, List.foldl_nil, evStep_eq, hb]
  have two : ∀ (L₁ L₂ : List (List Sym)) (x y z : List (Token ⊕ Bool)),
      Within (fun st u => evStep u st) L₁ x M → L₁.foldl (fun st u => evStep u st) x = y →
      Within (fun st u => evStep u st) L₂ y M → L₂.foldl (fun st u => evStep u st) y = z →
      Within (fun st u => evStep u st) (L₁ ++ L₂) x M ∧
        (L₁ ++ L₂).foldl (fun st u => evStep u st) x = z := by
    intro L₁ L₂ x y z h1 h2 h3 h4
    exact ⟨within_append h1 (h2 ▸ h3), by rw [List.foldl_append, h2, h4]⟩
  induction φ generalizing s with
  | verum =>
      exact one [.inl .verum] s _ rfl (by simp [lexemes] at hM; omega)
        (by simp [lexemes] at hM; simp; omega)
  | atom a =>
      simp only [lexemes, List.reverse_singleton,
        List.map_cons, List.map_nil]
      refine one (atomLex a) s (evalOne (mOf Y) (.atom a) :: s) ?_
        (by simp [lexemes] at hM; omega)
        (by simp [lexemes] at hM; simp only [List.length_cons]; omega)
      cases a with
      | eq => rfl
      | ord o => cases o <;> rfl
      | rel P ts =>
          rw [show (atomLex (.rel P ts)).head? = some (.inl .rel) by
            simp [atomLex, atomPieces, withMk]]
          simp only [eop, evOp, keyK_atomLex, mOf, evalOne, atomOne]
  | neg φ ih =>
      have hM' := hM
      simp only [lexemes, List.length_cons] at hM'
      obtain ⟨h1, h2⟩ := ih hφ s (by omega)
      simp only [lexemes, List.reverse_cons, List.map_append,
        List.reverse_nil, List.nil_append,
        List.map_cons, List.map_nil]
      have h5 := one [.inl .neg] (evalOne (mOf Y) φ :: s) ((!evalOne (mOf Y) φ) :: s)
        (by simp [eop, evOp]) (by simp; omega) (by simp; omega)
      simp only [List.reverse_singleton] at h5
      exact two _ _ _ _ _ h1 h2 h5.1 (by rw [h5.2]; simp [evalOne])
  | and φ ψ ih₁ ih₂ =>
      have hM' := hM
      simp only [lexemes, List.length_cons, List.length_append] at hM'
      obtain ⟨h1, h2⟩ := ih₂ hφ.2 s (by omega)
      have hp₁ := lexemes_ne φ
      have hp₂ := lexemes_ne ψ
      obtain ⟨h3, h4⟩ := ih₁ hφ.1 (evalOne (mOf Y) ψ :: s) (by simp; omega)
      simp only [lexemes, List.reverse_cons, List.reverse_append, List.map_append,
        List.reverse_nil, List.nil_append, List.map_cons, List.map_nil, List.append_assoc]
      have h5 := one [.inl .and] (evalOne (mOf Y) φ :: evalOne (mOf Y) ψ :: s)
        ((evalOne (mOf Y) φ && evalOne (mOf Y) ψ) :: s) (by simp [eop, evOp])
        (by simp; omega) (by simp; omega)
      simp only [List.reverse_singleton] at h5
      obtain ⟨h6, h7⟩ := two _ _ _ _ _ h3 h4 h5.1 h5.2
      exact two _ _ _ _ _ h1 h2 h6 (by rw [h7]; simp [evalOne])
  | or φ ψ ih₁ ih₂ =>
      have hM' := hM
      simp only [lexemes, List.length_cons, List.length_append] at hM'
      obtain ⟨h1, h2⟩ := ih₂ hφ.2 s (by omega)
      have hp₁ := lexemes_ne φ
      have hp₂ := lexemes_ne ψ
      obtain ⟨h3, h4⟩ := ih₁ hφ.1 (evalOne (mOf Y) ψ :: s) (by simp; omega)
      simp only [lexemes, List.reverse_cons, List.reverse_append, List.map_append,
        List.reverse_nil, List.nil_append, List.map_cons, List.map_nil, List.append_assoc]
      have h5 := one [.inl .or] (evalOne (mOf Y) φ :: evalOne (mOf Y) ψ :: s)
        ((evalOne (mOf Y) φ || evalOne (mOf Y) ψ) :: s) (by simp [eop, evOp])
        (by simp; omega) (by simp; omega)
      simp only [List.reverse_singleton] at h5
      obtain ⟨h6, h7⟩ := two _ _ _ _ _ h3 h4 h5.1 h5.2
      exact two _ _ _ _ _ h1 h2 h6 (by rw [h7]; simp [evalOne])
  | ex v φ ih =>
      have hM' := hM
      simp only [lexemes, List.length_cons] at hM'
      obtain ⟨h1, h2⟩ := ih hφ s (by omega)
      simp only [lexemes, List.reverse_cons, List.map_append,
        List.reverse_nil, List.nil_append,
        List.map_cons, List.map_nil, List.append_assoc]
      have hv := one [.inl (varToken v)] (evalOne (mOf Y) φ :: s) (evalOne (mOf Y) φ :: s)
        (by cases v <;> rfl) (by simp; omega) (by simp; omega)
      have he := one [.inl .ex] (evalOne (mOf Y) φ :: s) (evalOne (mOf Y) φ :: s) rfl
        (by simp; omega) (by simp; omega)
      simp only [List.reverse_singleton] at hv he
      obtain ⟨h6, h7⟩ := two _ _ _ _ _ hv.1 hv.2 he.1 he.2
      exact two _ _ _ _ _ h1 h2 h6 (by rw [h7]; simp [evalOne])
  | all v φ ih =>
      have hM' := hM
      simp only [lexemes, List.length_cons] at hM'
      obtain ⟨h1, h2⟩ := ih hφ s (by omega)
      simp only [lexemes, List.reverse_cons, List.map_append,
        List.reverse_nil, List.nil_append,
        List.map_cons, List.map_nil, List.append_assoc]
      have hv := one [.inl (varToken v)] (evalOne (mOf Y) φ :: s) (evalOne (mOf Y) φ :: s)
        (by cases v <;> rfl) (by simp; omega) (by simp; omega)
      have he := one [.inl .all] (evalOne (mOf Y) φ :: s) (evalOne (mOf Y) φ :: s) rfl
        (by simp; omega) (by simp; omega)
      simp only [List.reverse_singleton] at hv he
      obtain ⟨h6, h7⟩ := two _ _ _ _ _ hv.1 hv.2 he.1 he.2
      exact two _ _ _ _ _ h1 h2 h6 (by rw [h7]; simp [evalOne])
  | exGe n v φ _ih => exact hφ.elim

/-- The key of a lexed atom is computed in polynomial time. -/
theorem pt_keyK : PolyTime keyK :=
  polyTime_append (polyTime_comp (g := lefts) (polyTime_beforeSep isT) polyTime_lefts)
    (polyTime_comp (polyTime_filter isT) (polyTime_map _))

/-- The test whether a computed key is an entry of a computed guess is in polynomial time. -/
theorem pt_memK {Ω : Type} [Fintype Ω] {k Y : List Ω → List Token} (hk : PolyTime k)
    (hY : PolyTime Y) : PolyTime (fun w => [memK (k w) (Y w)]) := by
  have hK : PolyTime (fun z : List (Token ⊕ Token) =>
      if decide (lefts z = rights z) then [()] else []) :=
    pt_if _ (polyTime_decide_eq polyTime_lefts polyTime_rights) (polyTime_const [()])
      (polyTime_const [])
  have hh : PolyTime (fun w => hitsK (k w) (Y w)) :=
    pt_piecesK isAndT (K := fun e k => if decide (e = k) then [()] else []) hK hY hk
  exact pt_head (fun o => o.isSome) hh

/-- Every operation of the evaluation is computed in polynomial time. -/
theorem pt_evOp (i : EOp) : PolyTime (fun z : List (Sym ⊕ (Token ⊕ Bool)) =>
    evOp i (lefts z).reverse (lefts (rights z)) (rights (rights z))) := by
  have hrr : PolyTime (fun z : List (Sym ⊕ (Token ⊕ Bool)) => rights (rights z)) :=
    polyTime_comp polyTime_rights polyTime_rights
  cases i with
  | push b => exact polyTime_cons b hrr
  | key =>
      exact polyTime_append (pt_memK (polyTime_comp (polyTime_comp polyTime_lefts
        polyTime_reverse) pt_keyK) (polyTime_comp polyTime_rights polyTime_lefts)) hrr
  | neg =>
      exact polyTime_append (polyTime_comp (polyTime_comp hrr (polyTime_take 1))
        (polyTime_map not)) (polyTime_comp hrr (polyTime_drop 1))
  | and =>
      exact polyTime_append (polyTime_comp (polyTime_comp hrr (polyTime_take 2))
        (polyTime_all id)) (polyTime_comp hrr (polyTime_drop 2))
  | or =>
      exact polyTime_append (polyTime_comp (polyTime_comp hrr (polyTime_take 2))
        (polyTime_any id)) (polyTime_comp hrr (polyTime_drop 2))
  | skip => exact hrr

/-- One step of the evaluation is computed in polynomial time. -/
theorem pt_evStep : PolyTime (fun z : List (Sym ⊕ (Token ⊕ Bool)) =>
    evStep (lefts z) (rights z)) := by
  have hsel : ∀ i, PolyTime (fun z : List (Sym ⊕ (Token ⊕ Bool)) =>
      [decide (eop (lefts z).reverse.head? = i)]) := fun i =>
    polyTime_comp (polyTime_comp polyTime_lefts polyTime_reverse)
      (polyTime_ofHead (fun o => [decide (eop o = i)]))
  have hf : ∀ i, PolyTime (fun z : List (Sym ⊕ (Token ⊕ Bool)) =>
      (lefts (rights z)).map Sum.inl ++
        (evOp i (lefts z).reverse (lefts (rights z)) (rights (rights z))).map Sum.inr) :=
    fun i => polyTime_tagged (polyTime_comp polyTime_rights polyTime_lefts) (pt_evOp i)
  exact polyTime_of_eq (polyTime_cases (fun z => eop (lefts z).reverse.head?) hsel
    (fun i z => (lefts (rights z)).map Sum.inl ++
      (evOp i (lefts z).reverse (lefts (rights z)) (rights (rights z))).map Sum.inr) hf)
    fun z => rfl

/-- The truth value computed by the evaluation on the tokens `T` with the guess `Y` and the
budget `M`. -/
def evalB (M : ℕ) (T Y : List Token) : Bool :=
  (rights (foldP isA evStep M (lex T).reverse (Y.map Sum.inl))).head?.getD false

/-- The evaluation is computed in polynomial time, for a polynomial budget. -/
theorem pt_evalB {Ω : Type} [Fintype Ω] (B : Polynomial ℕ) {T Y : List Ω → List Token}
    (hT : PolyTime T) (hY : PolyTime Y) :
    PolyTime (fun w => [evalB (B.eval w.length) (T w) (Y w)]) := by
  have h := pt_foldP isA pt_evStep (polyTime_comp (polyTime_comp hT pt_lex) polyTime_reverse)
    (polyTime_comp hY (polyTime_map Sum.inl)) B
  exact polyTime_comp (polyTime_comp h polyTime_rights)
    (polyTime_ofHead (fun o => [o.getD false]))

/-- On the tokens of a formula without counting quantifiers, the evaluation computes its truth
value in the one-element structure given by the guess, if the budget is large enough. -/
theorem evalB_tokens (M : ℕ) (φ : Formula ℕ ℕ) (hφ : φ.CountingFree) (Y : List Token)
    (hM : Y.length + (lexemes φ).length ≤ M) :
    evalB M (tokens φ) Y = evalOne (mOf Y) φ := by
  obtain ⟨h1, h2⟩ := ev_formula Y φ hφ [] M (by simpa using hM)
  have h0 : evStep [] (Y.map Sum.inl ++ ([] : List Bool).map Sum.inr) =
      Y.map Sum.inl ++ ([] : List Bool).map Sum.inr := by
    simp [evStep, eop, evOp]
  have hw : Within (fun st u => evStep u st) ([] :: (lexemes φ).reverse.map List.reverse)
      (Y.map Sum.inl ++ ([] : List Bool).map Sum.inr) M := by
    rw [← List.singleton_append]
    refine within_append (within_single (by simp; omega) (by rw [h0]; simp; omega)) ?_
    have h0' : evStep [] (Y.map Sum.inl) = Y.map Sum.inl := by simpa using h0
    simpa [h0'] using h1
  have hY : Y.map (Sum.inl : Token → Token ⊕ Bool) = Y.map Sum.inl ++
      ([] : List Bool).map Sum.inr := by simp
  rw [evalB, hY, foldP_eq _ _ _ _ _ (by rw [revLex_split]; exact hw), revLex_split,
    List.foldl_cons, h0, h2]
  simp

/-! ### Lengths of words, codes and lexemes -/

/-- A word has at least as many letters as it has blocks of a given width. -/
theorem length_blocksOfWidth_le {Γ : Type} (k : ℕ) (w : List Γ) :
    (blocksOfWidth k w).length ≤ w.length := by
  induction h : w.length using Nat.strong_induction_on generalizing w with
  | _ n ih =>
    rw [blocksOfWidth]
    split_ifs with h0
    · simp
    · have hk : k ≠ 0 := fun hk => h0 (Or.inl hk)
      have hw : w ≠ [] := fun hw => h0 (Or.inr hw)
      have hl : w.length ≠ 0 := fun h' => hw (List.eq_nil_of_length_eq_zero h')
      have := ih (w.drop k).length (by rw [List.length_drop]; omega) (w.drop k) rfl
      rw [List.length_drop] at this
      simp only [List.length_cons]
      omega

/-- Reading a binary word as tokens gives at most as many tokens as the word has bits. -/
theorem length_dec_le (w : Word) : (dec w).length ≤ w.length := by
  rw [dec]
  refine (length_flatMap_le _ _ 1 fun b _ => ?_).trans ?_
  · cases CodeFacts.tokenOf b <;> simp
  · simpa using length_blocksOfWidth_le 5 w

/-- The tokens of an atom are at least one token. -/
theorem one_le_length_atomTokens (a : Atom ℕ ℕ) : 1 ≤ (atomTokens a).length :=
  List.length_pos_of_ne_nil (StepsOnTokens.atomTokens_ne a)

/-- A formula has at most as many lexemes as tokens. -/
theorem length_lexemes_le (φ : Formula ℕ ℕ) : (lexemes φ).length ≤ (tokens φ).length := by
  induction φ with
  | atom a => simpa [lexemes, tokens] using one_le_length_atomTokens a
  | _ => simp [lexemes, tokens] <;> omega

/-- The length of the pair of two binary words. -/
theorem length_pair (x y : Word) :
    (Lax434930.Certificates.pair x y).length = 2 * x.length + 1 + y.length := by
  rw [pair_eq]
  induction x with
  | nil => simp; omega
  | cons b x ih => simp only [List.flatMap_cons, List.length_append] at ih ⊢; simp; omega

/-! ### Guessed truth values for the one-element check -/

/-- The token `neg`, which ends the guessed truth values of the one-element check. -/
def isNegT : Token → Bool
  | .neg => true
  | _ => false

/-- The key of a predicate name with an arity, as read by the one-element check. -/
def keyOf (P n : ℕ) : List Token :=
  Token.rel :: numTokens P ++ List.replicate (n + 2) Token.zero

/-- The guessed entry of an atom: its key, if the atom holds as `m` says. -/
def oneEntry (m : ℕ → ℕ → Bool) : Atom ℕ ℕ → List Token
  | .rel P ts => if m P ts.length then keyOf P ts.length ++ [Token.and] else []
  | _ => []

/-- The guessed truth values of the atoms of `φ` that hold as `m` says. -/
def oneGuess (m : ℕ → ℕ → Bool) (φ : Formula ℕ ℕ) : List Token :=
  (atomList φ).flatMap (oneEntry m)

/-- A key is an entry of a guess exactly when it is among its pieces. -/
theorem memK_iff (k Y : List Token) : memK k Y = true ↔ k ∈ Y.splitOnP isAndT := by
  unfold memK hitsK
  constructor
  · intro h
    by_contra hk
    have : (Y.splitOnP isAndT).flatMap (fun e => if decide (e = k) then [()] else []) = [] := by
      rw [List.flatMap_eq_nil_iff]
      intro e he
      have : e ≠ k := fun h' => hk (h' ▸ he)
      simp [this]
    rw [this] at h
    simp at h
  · intro hk
    have : (Y.splitOnP isAndT).flatMap (fun e => if decide (e = k) then [()] else []) ≠ [] := by
      intro h0
      have := (List.flatMap_eq_nil_iff.1 h0) k hk
      simp at this
    cases h : (Y.splitOnP isAndT).flatMap (fun e => if decide (e = k) then [()] else []) with
    | nil => exact absurd h this
    | cons a l => simp

/-- No token of a key is `and`. -/
theorem isAndT_keyOf (P n : ℕ) : ∀ a ∈ keyOf P n, isAndT a = false := by
  intro a ha
  simp only [keyOf, CodeFacts.numTokens_eq, List.cons_append, List.mem_cons, List.mem_append,
    List.mem_replicate, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | (h | rfl) | ⟨_, rfl⟩
  · rfl
  · exact isAndT_digits P a h
  · rfl
  · rfl

/-- A key determines the name and the arity. -/
theorem keyOf_inj {P n P' n' : ℕ} (h : keyOf P n = keyOf P' n') : P = P' ∧ n = n' := by
  simp only [keyOf, CodeFacts.numTokens_eq, List.cons_append, List.cons.injEq, true_and,
    List.append_assoc] at h
  have h1 := congrArg (beforeSep CodeFacts.isStopT) h
  have h2 := congrArg (afterSep CodeFacts.isStopT) h
  rw [beforeSep_append_cons _ (CodeFacts.isStopT_digits P) rfl,
    beforeSep_append_cons _ (CodeFacts.isStopT_digits P') rfl] at h1
  rw [afterSep_append_cons _ (CodeFacts.isStopT_digits P) rfl,
    afterSep_append_cons _ (CodeFacts.isStopT_digits P') rfl] at h2
  exact ⟨digits_inj h1, by simpa using congrArg List.length h2⟩

/-- The guess `oneGuess m φ` as the list of its entries. -/
theorem oneGuess_eq (m : ℕ → ℕ → Bool) (L : List (Atom ℕ ℕ)) :
    L.flatMap (oneEntry m) = (L.filterMap (fun a => match a with
      | .rel P ts => if m P ts.length then some (P, ts.length) else none
      | _ => none)).flatMap (fun q => keyOf q.1 q.2 ++ [Token.and]) := by
  induction L with
  | nil => rfl
  | cons a L ih =>
      cases a with
      | eq s t => simpa [oneEntry] using ih
      | ord o s t => simpa [oneEntry] using ih
      | rel P ts =>
          by_cases hm : m P ts.length = true
          · simp [oneEntry, hm, ih]
          · simp [oneEntry, hm, ih]

/-- On the names of the atoms of `φ`, the guess `oneGuess m φ` gives back `m`. -/
theorem mOf_oneGuess (m : ℕ → ℕ → Bool) (φ : Formula ℕ ℕ) (P : ℕ) (ts : List (Term ℕ))
    (ha : Atom.rel P ts ∈ atomList φ) : mOf (oneGuess m φ) P ts.length = m P ts.length := by
  have hsplit := split_sep isAndT Token.and rfl (fun q : ℕ × ℕ => keyOf q.1 q.2)
    ((atomList φ).filterMap (fun a => match a with
      | .rel P ts => if m P ts.length then some (P, ts.length) else none
      | _ => none)) (fun q _ => isAndT_keyOf q.1 q.2)
  have e : mOf (oneGuess m φ) P ts.length = memK (keyOf P ts.length) (oneGuess m φ) := rfl
  rw [e, oneGuess, oneGuess_eq]
  cases hm : m P ts.length with
  | true =>
      rw [memK_iff, hsplit]
      refine List.mem_append_left _ (List.mem_map.2 ⟨(P, ts.length), ?_, rfl⟩)
      exact List.mem_filterMap.2 ⟨_, ha, by simp [hm]⟩
  | false =>
      rw [Bool.eq_false_iff]
      intro h
      rw [memK_iff, hsplit] at h
      rcases List.mem_append.1 h with h | h
      · obtain ⟨q, hq, hk⟩ := List.mem_map.1 h
        obtain ⟨a, _, hqa⟩ := List.mem_filterMap.1 hq
        obtain ⟨h1, h2⟩ := keyOf_inj hk
        cases a with
        | eq s t => simp at hqa
        | ord o s t => simp at hqa
        | rel P' ts' =>
            by_cases hm' : m P' ts'.length = true
            · simp only [hm', if_true, Option.some.injEq] at hqa
              subst hqa
              simp only at h1 h2
              rw [← h1, ← h2, hm'] at hm
              exact Bool.noConfusion hm
            · simp [hm'] at hqa
      · simp [keyOf] at h

/-- The truth value in a one-element structure depends only on the atoms of the formula. -/
theorem evalOne_congr (m m' : ℕ → ℕ → Bool) (φ : Formula ℕ ℕ)
    (h : ∀ P ts, Atom.rel P ts ∈ atomList φ → m P ts.length = m' P ts.length) :
    evalOne m φ = evalOne m' φ := by
  induction φ with
  | verum => rfl
  | atom a =>
      cases a with
      | eq s t => rfl
      | ord o s t => cases o <;> rfl
      | rel P ts => exact h P ts (by simp [atomList])
  | neg φ ih => simp [evalOne, ih h]
  | and φ ψ ih₁ ih₂ =>
      simp [evalOne, ih₁ fun P ts hm => h P ts (by simp [atomList, hm]),
        ih₂ fun P ts hm => h P ts (by simp [atomList, hm])]
  | or φ ψ ih₁ ih₂ =>
      simp [evalOne, ih₁ fun P ts hm => h P ts (by simp [atomList, hm]),
        ih₂ fun P ts hm => h P ts (by simp [atomList, hm])]
  | ex v φ ih => simp [evalOne, ih h]
  | all v φ ih => simp [evalOne, ih h]
  | exGe n v φ ih => simp [evalOne, ih h]

/-- The tokens of the atoms of a formula form a sublist of its tokens. -/
theorem atoms_sublist (φ : Formula ℕ ℕ) :
    List.Sublist ((atomList φ).flatMap atomTokens) (tokens φ) := by
  induction φ with
  | verum => exact List.nil_sublist _
  | atom a => simp [atomList, tokens]
  | neg φ ih => exact ih.cons _
  | and φ ψ ih₁ ih₂ =>
      simp only [atomList, List.flatMap_append] at ih₁ ih₂ ⊢
      exact (ih₁.append ih₂).cons _
  | or φ ψ ih₁ ih₂ =>
      simp only [atomList, List.flatMap_append] at ih₁ ih₂ ⊢
      exact (ih₁.append ih₂).cons _
  | ex v φ ih => exact (ih.cons _).cons _
  | all v φ ih => exact (ih.cons _).cons _
  | exGe n v φ ih =>
      exact (((ih.cons _).trans (List.sublist_append_right _ _))).cons _

/-- The guessed entry of an atom is at most three times as long as the atom's tokens. -/
theorem length_oneEntry (m : ℕ → ℕ → Bool) (a : Atom ℕ ℕ) :
    (oneEntry m a).length ≤ 3 * (atomTokens a).length := by
  cases a with
  | eq s t => simp [oneEntry]
  | ord o s t => simp [oneEntry]
  | rel P ts =>
      have := CodeFacts.length_le_flatMap_termTokens ts
      by_cases hm : m P ts.length = true
      · simp only [oneEntry, hm, if_true, keyOf, atomTokens, List.length_append,
          List.length_cons, List.length_replicate]
        omega
      · simp [oneEntry, hm]

/-- The guess `oneGuess m φ` is at most three times as long as the tokens of `φ`. -/
theorem length_oneGuess (m : ℕ → ℕ → Bool) (φ : Formula ℕ ℕ) :
    (oneGuess m φ).length ≤ 3 * (tokens φ).length := by
  have hs := (atoms_sublist φ).length_le
  have : ∀ L : List (Atom ℕ ℕ), (L.flatMap (oneEntry m)).length ≤
      3 * (L.flatMap atomTokens).length := by
    intro L
    induction L with
    | nil => simp
    | cons a L ih =>
        have := length_oneEntry m a
        simp only [List.flatMap_cons, List.length_append]
        omega
  exact (this _).trans (by omega)

/-- No token of the guess `oneGuess m φ` is `neg`. -/
theorem isNegT_oneGuess (m : ℕ → ℕ → Bool) (φ : Formula ℕ ℕ) :
    ∀ a ∈ oneGuess m φ, isNegT a = false := by
  intro a ha
  obtain ⟨b, _, hb⟩ := List.mem_flatMap.1 ha
  cases b with
  | eq s t => simp [oneEntry] at hb
  | ord o s t => simp [oneEntry] at hb
  | rel P ts =>
      by_cases hm : m P ts.length = true
      · simp only [oneEntry, hm, if_true, keyOf, CodeFacts.numTokens_eq, List.cons_append,
          List.mem_append, List.mem_cons, List.mem_replicate, List.not_mem_nil,
          or_false] at hb
        rcases hb with rfl | (((h | rfl) | ⟨_, rfl⟩) | rfl)
        · rfl
        · obtain ⟨c, _, rfl⟩ := List.mem_map.1 h
          cases c <;> rfl
        · rfl
        · rfl
        · rfl
      · simp [oneEntry, hm] at hb

/-! ### Step 4 as a function on formulas -/

section
variable {ν κ : Type}

/-- The atom `P_θ(u)` of Step 4 for `θ = ∃v η`. -/
abbrev frQ (v : Var) (η : Formula (Name ν κ) κ) : Formula (Name ν κ) κ :=
  Lax238815.QuantifierElimination.fresh v η

/-- Step 4 on a formula over the names of Step 4: every `∃v η` is replaced by `P_{∃v η}(u)`,
innermost first, with the list of the pairs `v, η` set aside, those of the right operand of a
conjunction or a disjunction first. -/
def qe : Formula (Name ν κ) κ → Formula (Name ν κ) κ × List (Var × Formula (Name ν κ) κ)
  | .verum => (.verum, [])
  | .atom a => (.atom a, [])
  | .neg φ => (.neg (qe φ).1, (qe φ).2)
  | .and φ ψ => (.and (qe φ).1 (qe ψ).1, (qe ψ).2 ++ (qe φ).2)
  | .or φ ψ => (.or (qe φ).1 (qe ψ).1, (qe ψ).2 ++ (qe φ).2)
  | .ex v φ => (frQ v (qe φ).1, (qe φ).2 ++ [(v, (qe φ).1)])
  | .all v φ => (.all v φ, [])
  | .exGe n v φ => (.exGe n v φ, [])

/-- A sequence of replacements of Step 4, with the list of the pairs set aside. -/
inductive Steps : Formula (Name ν κ) κ → Formula (Name ν κ) κ →
    List (Var × Formula (Name ν κ) κ) → Prop
  | nil (ψ : Formula (Name ν κ) κ) : Steps ψ ψ []
  | cons (ψ ψ' ψ'' : Formula (Name ν κ) κ) (v : Var) (η : Formula (Name ν κ) κ)
      (l : List (Var × Formula (Name ν κ) κ)) (hη : η.QuantifierFree)
      (hrep : Replace (.ex v η) (frQ v η) ψ ψ') (h : Steps ψ' ψ'' l) :
      Steps ψ ψ'' ((v, η) :: l)

/-- Two sequences of replacements in a row form one. -/
theorem steps_trans {a b c : Formula (Name ν κ) κ} {l₁ l₂ : List (Var × Formula (Name ν κ) κ)}
    (h₁ : Steps a b l₁) (h₂ : Steps b c l₂) : Steps a c (l₁ ++ l₂) := by
  induction h₁ with
  | nil => exact h₂
  | cons ψ ψ' ψ'' v η l hη hrep _ ih => exact Steps.cons _ _ _ v η _ hη hrep (ih h₂)

/-- Replacements inside a context are replacements of the whole formula. -/
theorem steps_ctx (C : Formula (Name ν κ) κ → Formula (Name ν κ) κ)
    (hC : ∀ θ π a b, Replace θ π a b → Replace θ π (C a) (C b)) {a b : Formula (Name ν κ) κ}
    {l : List (Var × Formula (Name ν κ) κ)} (h : Steps a b l) : Steps (C a) (C b) l := by
  induction h with
  | nil => exact Steps.nil _
  | cons ψ ψ' ψ'' v η l hη hrep _ ih => exact Steps.cons _ _ _ v η _ hη (hC _ _ _ _ hrep) ih

/-- Replacements that end in a quantifier-free formula form a run. -/
theorem run_of_steps {a b : Formula (Name ν κ) κ} {l : List (Var × Formula (Name ν κ) κ)}
    (h : Steps a b l) (hb : b.QuantifierFree) : Run a b l := by
  induction h with
  | nil ψ => exact Run.done ψ hb
  | cons ψ ψ' ψ'' v η l hη hrep _ ih => exact Run.step ψ ψ' ψ'' v η l hη hrep (ih hb)

/-- The formula has no `∀` and no counting quantifier, and its predicate names are old. -/
def OldPlain : Formula (Name ν κ) κ → Prop
  | .verum => True
  | .atom a => ∀ θ ts, a ≠ .rel (.sub θ) ts
  | .neg φ => OldPlain φ
  | .and φ ψ => OldPlain φ ∧ OldPlain ψ
  | .or φ ψ => OldPlain φ ∧ OldPlain ψ
  | .ex _ φ => OldPlain φ
  | .all _ _ => False
  | .exGe _ _ _ => False

/-- The input of Step 4 over its names has no `∀`, and its names are old. -/
theorem oldPlain_start (φ : Formula ν κ) (h : φ.CountingFree) : OldPlain (start φ) := by
  induction φ with
  | atom a => cases a <;> simp [start, OldPlain, Lax238815.QuantifierElimination.oldAtom]
  | exGe n v φ _ => exact h.elim
  | _ => simp_all [start, OldPlain, Formula.CountingFree]

/-- On a formula without `∀`, the function `qe` carries out replacements of Step 4, and its
result is quantifier-free. -/
theorem steps_qe (ψ : Formula (Name ν κ) κ) (h : OldPlain ψ) :
    Steps ψ (qe ψ).1 (qe ψ).2 ∧ (qe ψ).1.QuantifierFree := by
  induction ψ with
  | verum => exact ⟨Steps.nil _, trivial⟩
  | atom a => exact ⟨Steps.nil _, trivial⟩
  | neg φ ih =>
      obtain ⟨h1, h2⟩ := ih h
      exact ⟨steps_ctx Formula.neg (fun θ π a b hr => Replace.neg a b hr) h1, h2⟩
  | and φ ψ ih₁ ih₂ =>
      obtain ⟨h1, h2⟩ := ih₁ h.1
      obtain ⟨h3, h4⟩ := ih₂ h.2
      exact ⟨steps_trans (steps_ctx (Formula.and φ)
        (fun θ π a b hr => Replace.andRight a b φ hr) h3)
        (steps_ctx (fun a => Formula.and a (qe ψ).1)
          (fun θ π a b hr => Replace.andLeft a b _ hr) h1), h2, h4⟩
  | or φ ψ ih₁ ih₂ =>
      obtain ⟨h1, h2⟩ := ih₁ h.1
      obtain ⟨h3, h4⟩ := ih₂ h.2
      exact ⟨steps_trans (steps_ctx (Formula.or φ)
        (fun θ π a b hr => Replace.orRight a b φ hr) h3)
        (steps_ctx (fun a => Formula.or a (qe ψ).1)
          (fun θ π a b hr => Replace.orLeft a b _ hr) h1), h2, h4⟩
  | ex v φ ih =>
      obtain ⟨h1, h2⟩ := ih h
      exact ⟨steps_trans (steps_ctx (Formula.ex v) (fun θ π a b hr => Replace.ex v a b hr) h1)
        (Steps.cons _ _ _ v _ [] h2 Replace.here (Steps.nil _)), trivial⟩
  | all v φ _ => exact h.elim
  | exGe n v φ _ => exact h.elim

/-- The function `qe` gives a run of Step 4 on the input. -/
theorem run_start (φ : Formula ν κ) (h : φ.CountingFree) :
    Run (start φ) (qe (start φ)).1 (qe (start φ)).2 :=
  run_of_steps (steps_qe _ (oldPlain_start φ h)).1 (steps_qe _ (oldPlain_start φ h)).2

/-- On formulas without `∀` and with old names only, the result of `qe` determines the
formula. -/
theorem qe_inj : ∀ ψ : Formula (Name ν κ) κ, OldPlain ψ → ∀ ψ', OldPlain ψ' →
    (qe ψ).1 = (qe ψ').1 → ψ = ψ' := by
  intro ψ
  induction ψ with
  | verum =>
      intro _h ψ' h' e
      cases ψ' <;>
        simp_all [qe, frQ, Lax238815.QuantifierElimination.fresh, Formula.rel, OldPlain]
  | atom a =>
      intro h ψ' h' e
      cases ψ' with
      | ex v φ =>
          simp only [qe, frQ, Lax238815.QuantifierElimination.fresh, Formula.rel,
            Formula.atom.injEq] at e
          exact absurd e (h _ _)
      | _ => simp_all [qe, OldPlain]
  | neg φ ih =>
      intro h ψ' h' e
      cases ψ' with
      | neg φ' =>
          simp only [qe, Formula.neg.injEq] at e
          rw [ih h φ' h' e]
      | _ => simp_all [qe, frQ, Lax238815.QuantifierElimination.fresh, Formula.rel, OldPlain]
  | and φ ψ ih₁ ih₂ =>
      intro h ψ' h' e
      cases ψ' with
      | and φ' ψ'' =>
          simp only [qe, Formula.and.injEq] at e
          rw [ih₁ h.1 φ' h'.1 e.1, ih₂ h.2 ψ'' h'.2 e.2]
      | _ => simp_all [qe, frQ, Lax238815.QuantifierElimination.fresh, Formula.rel, OldPlain]
  | or φ ψ ih₁ ih₂ =>
      intro h ψ' h' e
      cases ψ' with
      | or φ' ψ'' =>
          simp only [qe, Formula.or.injEq] at e
          rw [ih₁ h.1 φ' h'.1 e.1, ih₂ h.2 ψ'' h'.2 e.2]
      | _ => simp_all [qe, frQ, Lax238815.QuantifierElimination.fresh, Formula.rel, OldPlain]
  | ex v φ ih =>
      intro h ψ' h' e
      cases ψ' with
      | ex v' φ' =>
          simp only [qe, frQ, Lax238815.QuantifierElimination.fresh, Formula.rel,
            Formula.atom.injEq, Atom.rel.injEq, Name.sub.injEq, Formula.ex.injEq] at e
          rw [e.1.1, ih h φ' h' e.1.2]
      | atom a =>
          simp only [qe, frQ, Lax238815.QuantifierElimination.fresh, Formula.rel,
            Formula.atom.injEq] at e
          exact absurd e.symm (h' _ _)
      | _ => simp_all [qe, frQ, Lax238815.QuantifierElimination.fresh, Formula.rel, OldPlain]
  | all v φ _ => exact fun h => h.elim
  | exGe n v φ _ => exact fun h => h.elim

end

/-! ### The numbering of the names of Step 4 -/

section
variable {ν : Type}

/-- The number written for the name of a fresh predicate: the bits of the tokens of a formula
and a final `1`. -/
def nNum (τ : Formula ℕ ℕ) : ℕ := binValue ((tokens τ).flatMap Token.bits ++ [true])

/-- Distinct formulas get distinct numbers. -/
theorem nNum_injective : Function.Injective nNum := by
  intro a b h
  have h1 := congrArg Nat.bits h
  simp only [nNum, bits_binValue_append_true, List.append_cancel_right_eq] at h1
  exact CodeFacts.tokens_injective (CodeFacts.flatMap_bits_injective h1)

/-- The old names numbered by `g`, the fresh ones by `0`. -/
def oldN (g : ν → ℕ) : Name ν ℕ → ℕ
  | .old P => g P
  | .sub _ => 0

open Classical in
/-- The numbering of the names of Step 4: an old name `P` by `2 g(P) + 1`, the fresh name of
`∃v η` obtained from `∃v ψ` by the number of `∃v ψ` with its names numbered by `g`, doubled. -/
noncomputable def fS (g : ν → ℕ) : Name ν ℕ → ℕ
  | .old P => 2 * g P + 1
  | .sub θ => if h : ∃ p : Var × Formula (Name ν ℕ) ℕ, OldPlain p.2 ∧ θ = .ex p.1 (qe p.2).1
      then 2 * nNum (.ex h.choose.1 (number (oldN g) id h.choose.2)) else 0

/-- The number of the fresh name obtained from `∃v ψ`. -/
theorem fS_sub (g : ν → ℕ) (v : Var) (ψ : Formula (Name ν ℕ) ℕ) (h : OldPlain ψ) :
    fS g (.sub (.ex v (qe ψ).1)) = 2 * nNum (.ex v (number (oldN g) id ψ)) := by
  have hex : ∃ p : Var × Formula (Name ν ℕ) ℕ, OldPlain p.2 ∧
      Formula.ex v (qe ψ).1 = .ex p.1 (qe p.2).1 := ⟨(v, ψ), h, rfl⟩
  rw [fS, dif_pos hex]
  have hs := hex.choose_spec
  generalize hex.choose = c at hs ⊢
  obtain ⟨h1, h2⟩ := hs
  simp only [Formula.ex.injEq] at h2
  rw [← h2.1, ← qe_inj _ h _ h1 h2.2]

end

/-! ### Step 4 on the numbered input -/

/-- The numbered input of Step 4 with `∀v` read as `¬∃v¬`. -/
def qA : Formula ℕ ℕ → Formula ℕ ℕ
  | .verum => .verum
  | .atom a => .atom a
  | .neg φ => .neg (qA φ)
  | .and φ ψ => .and (qA φ) (qA ψ)
  | .or φ ψ => .or (qA φ) (qA ψ)
  | .ex v φ => .ex v (qA φ)
  | .all v φ => .neg (.ex v (.neg (qA φ)))
  | .exGe n v φ => .exGe n v (qA φ)

/-- The fresh atom for `∃v α`, numbered by twice the number of `∃v α`. -/
def frN (v : Var) (α : Formula ℕ ℕ) : Formula ℕ ℕ :=
  Formula.rel (2 * nNum (.ex v α)) [Term.var (other v)]

/-- An atom with the number `P` of its name replaced by `2P + 1`. -/
def oddA : Atom ℕ ℕ → Atom ℕ ℕ
  | .rel P ts => .rel (2 * P + 1) ts
  | a => a

/-- Step 4 on the numbered input, with the numbered pairs set aside, each with its fresh
atom. -/
def qB : Formula ℕ ℕ → Formula ℕ ℕ × List (Var × Formula ℕ ℕ × Formula ℕ ℕ)
  | .verum => (.verum, [])
  | .atom a => (.atom (oddA a), [])
  | .neg φ => (.neg (qB φ).1, (qB φ).2)
  | .and φ ψ => (.and (qB φ).1 (qB ψ).1, (qB ψ).2 ++ (qB φ).2)
  | .or φ ψ => (.or (qB φ).1 (qB ψ).1, (qB ψ).2 ++ (qB φ).2)
  | .ex v φ => (frN v (qA φ), (qB φ).2 ++ [(v, (qB φ).1, frN v (qA φ))])
  | .all v φ => (.neg (frN v (.neg (qA φ))),
      (qB φ).2 ++ [(v, .neg (qB φ).1, frN v (.neg (qA φ)))])
  | .exGe _ _ _ => (.verum, [])

section
variable {ν : Type}

/-- The input of Step 4 with its names numbered is the numbered input read with `¬∃¬`. -/
theorem oldN_start (g : ν → ℕ) (φ : Formula ν ℕ) :
    number (oldN g) id (start φ) = qA (number g id φ) := by
  induction φ with
  | atom a =>
      cases a <;> simp [start, number, numberAtom, qA,
        Lax238815.QuantifierElimination.oldAtom, oldN]
  | _ => simp_all [start, number, qA]

/-- Step 4 and the numbering `fS g` on the input are `qB` on the numbered input. -/
theorem qe_number (g : ν → ℕ) (φ : Formula ν ℕ) (h : φ.CountingFree) :
    number (fS g) id (qe (start φ)).1 = (qB (number g id φ)).1 ∧
    (qe (start φ)).2.map (fun p => (p.1, number (fS g) id p.2, number (fS g) id (frQ p.1 p.2)))
      = (qB (number g id φ)).2 := by
  induction φ with
  | verum => exact ⟨rfl, rfl⟩
  | atom a =>
      cases a <;> simp [start, number, numberAtom, qe, qB, oddA,
        Lax238815.QuantifierElimination.oldAtom, fS]
  | neg φ ih =>
      obtain ⟨h1, h2⟩ := ih h
      exact ⟨by simp [start, qe, number, qB, h1], by simpa [start, qe, number, qB] using h2⟩
  | and φ ψ ih₁ ih₂ =>
      obtain ⟨h1, h2⟩ := ih₁ h.1
      obtain ⟨h3, h4⟩ := ih₂ h.2
      exact ⟨by simp [start, qe, number, qB, h1, h3], by simp [start, qe, number, qB, ← h2, ← h4]⟩
  | or φ ψ ih₁ ih₂ =>
      obtain ⟨h1, h2⟩ := ih₁ h.1
      obtain ⟨h3, h4⟩ := ih₂ h.2
      exact ⟨by simp [start, qe, number, qB, h1, h3], by simp [start, qe, number, qB, ← h2, ← h4]⟩
  | ex v φ ih =>
      obtain ⟨h1, h2⟩ := ih h
      have hf : number (fS g) id (frQ v (qe (start φ)).1) = frN v (qA (number g id φ)) := by
        simp only [frQ, Lax238815.QuantifierElimination.fresh, Formula.rel, number, numberAtom,
          List.map_cons, List.map_nil, numberTerm, frN]
        rw [fS_sub g v _ (oldPlain_start φ h), oldN_start]
      refine ⟨by simpa [start, qe, number, qB] using hf, ?_⟩
      simp only [start, qe, qB, number, List.map_append, List.map_cons, List.map_nil, h2, hf, h1]
  | all v φ ih =>
      obtain ⟨h1, h2⟩ := ih h
      have hp : OldPlain (Formula.neg (start φ)) := oldPlain_start φ h
      have hf : number (fS g) id (frQ v (.neg (qe (start φ)).1)) =
          frN v (.neg (qA (number g id φ))) := by
        have := fS_sub g v _ hp
        simp only [qe] at this
        simp only [frQ, Lax238815.QuantifierElimination.fresh, Formula.rel, number, numberAtom,
          List.map_cons, List.map_nil, numberTerm, frN]
        rw [this, number, oldN_start]
      refine ⟨by simpa [start, qe, number, qB] using hf, ?_⟩
      simp only [start, qe, qB, List.map_append, List.map_cons, List.map_nil, h2, hf, h1, number]
  | exGe n v φ _ => exact h.elim

end

/-! ### Renaming, regrouping and the numbering -/

section
variable {μ : Type}

/-- Numbering the names commutes with swapping the variables. -/
theorem number_swap (f : μ → ℕ) (ψ : Formula μ ℕ) :
    number f id (swap ψ) = swap (number f id ψ) := by
  have ht : ∀ t : Term ℕ, numberTerm id (swapTerm t) = swapTerm (numberTerm id t) := by
    intro t; cases t <;> rfl
  induction ψ with
  | atom a => cases a <;> simp [swap, number, numberAtom, swapAtom, ht]
  | _ => simp_all [swap, number]

/-- Numbering the names commutes with renaming the variables. -/
theorem number_rename (f : μ → ℕ) (v : Var) (ψ : Formula μ ℕ) :
    number f id (rename v ψ) = rename v (number f id ψ) := by
  cases v
  · exact number_swap f ψ
  · rfl

/-- Numbering the names commutes with replacing `y` by `x`. -/
theorem number_diag (f : μ → ℕ) (ψ : Formula μ ℕ) :
    number f id (diag ψ) = diag (number f id ψ) := by
  have ht : ∀ t : Term ℕ, numberTerm id (diagTerm t) = diagTerm (numberTerm id t) := by
    intro t; cases t <;> rfl
  induction ψ with
  | atom a => cases a <;> simp [diag, number, numberAtom, diagAtom, ht]
  | _ => simp_all [diag, number]

end

/-- The universal half of a numbered pair set aside. -/
def univN (p : Var × Formula ℕ ℕ × Formula ℕ ℕ) : Formula ℕ ℕ :=
  rename p.1 (Formula.imp p.2.1 p.2.2)

/-- The existential half of a numbered pair set aside. -/
def exN (p : Var × Formula ℕ ℕ × Formula ℕ ℕ) : Formula ℕ ℕ :=
  rename p.1 (Formula.imp p.2.2 p.2.1)

/-- An existential conjunct of Scott normal form: `∀x∃y (x ≠ y ∧ η)`. -/
def conjN (η : Formula ℕ ℕ) : Formula ℕ ℕ :=
  .all .x (.ex .y (.and (.neg (Formula.eq Term.x Term.y)) η))

/-- The numbered output of Step 4 after renaming and regrouping. -/
def outN (q : Formula ℕ ℕ × List (Var × Formula ℕ ℕ × Formula ℕ ℕ)) : Formula ℕ ℕ :=
  .and (.all .x (.all .y (Formula.bigAnd (q.1 :: q.2.map univN))))
    (Formula.bigAnd (q.2.map (fun p => conjN (distinct (exN p))) ++ [conjN .verum]))

/-- The existential conjuncts of Scott normal form, as a list. -/
theorem ofFn_chis {μ κ : Type} (G : Formula (Name μ κ) κ → Formula ℕ ℕ)
    (l : List (Var × Formula (Name μ κ) κ)) :
    List.ofFn (fun i => G (chis l i)) = l.map (fun p => G (distinct (exHalf p))) ++ [G .verum] := by
  rw [List.ofFn_succ', List.concat_eq_append]
  congr 1
  · have : (fun i : Fin l.length => G (chis l i.castSucc)) =
        fun i : Fin l.length => G (distinct (exHalf l[i])) := by
      funext i
      simp [chis, i.isLt]
    rw [this]
    exact List.ext_getElem (by simp) fun n h1 h2 => by simp
  · simp [chis]

/-- The numbered output of Step 4 is `outN` of the numbered results of `qe`. -/
theorem number_scottN {μ : Type} (f : Name μ ℕ → ℕ) (φ₀ : Formula (Name μ ℕ) ℕ)
    (l : List (Var × Formula (Name μ ℕ) ℕ)) :
    number f id (scott (chi φ₀ l) (chis l)) =
      outN (number f id φ₀,
        l.map (fun p => (p.1, number f id p.2, number f id (frQ p.1 p.2)))) := by
  have hu : ∀ p : Var × Formula (Name μ ℕ) ℕ, number f id (univHalf p) =
      univN (p.1, number f id p.2, number f id (frQ p.1 p.2)) := fun p => by
    simp only [univHalf, univN, number_rename]; rfl
  have hc : ∀ p : Var × Formula (Name μ ℕ) ℕ, number f id (Formula.all .x (.ex .y
      (.and (.neg (Formula.eq Term.x Term.y)) (distinct (exHalf p))))) =
      conjN (distinct (exN (p.1, number f id p.2, number f id (frQ p.1 p.2)))) := fun p => by
    simp only [conjN, distinct, exHalf, exN, number, number_diag, number_rename]; rfl
  have hG := ofFn_chis (fun χ => number f id (Formula.all .x (.ex .y
    (.and (.neg (Formula.eq Term.x Term.y)) χ)))) l
  simp only [scott, chi, outN, number, number_bigAnd, List.map_cons, List.map_map]
  rw [List.map_ofFn, show List.ofFn (number f id ∘ fun i => Formula.all Var.x (Formula.ex Var.y
    ((Formula.eq Term.x Term.y).neg.and (chis l i)))) = _ from hG]
  simp only [Function.comp_def, hu, hc]
  rfl

/-! ### The numbering is injective on the names of the output -/

section
variable {ν : Type}

/-- The names of the output of Step 4: old names, and fresh names of formulas `∃v η` obtained
by `qe`. -/
def Good (n : Name ν ℕ) : Prop :=
  (∃ P, n = .old P) ∨ ∃ (v : Var) (ψ : Formula (Name ν ℕ) ℕ), OldPlain ψ ∧ n = .sub (.ex v (qe ψ).1)

/-- Every predicate name of the formula is good. -/
def AllGood (ψ : Formula (Name ν ℕ) ℕ) : Prop :=
  ∀ P ts, Atom.rel P ts ∈ ψ.atoms → Good P

/-- Numbering the old names by `oldN g` is injective on formulas with old names only. -/
theorem number_oldN_inj (g : ν → ℕ) (hg : Function.Injective g) :
    ∀ ψ : Formula (Name ν ℕ) ℕ, OldPlain ψ → ∀ ψ', OldPlain ψ' →
      number (oldN g) id ψ = number (oldN g) id ψ' → ψ = ψ' := by
  have hts : ∀ ts : List (Term ℕ), ts.map (numberTerm id) = ts := fun ts => by
    conv_rhs => rw [← List.map_id ts]
    exact List.map_congr_left fun t _ => numberTerm_id t
  intro ψ
  induction ψ with
  | verum => intro _h ψ' h' e; cases ψ' <;> simp_all [number, OldPlain]
  | atom a =>
      intro h ψ' h' e
      cases ψ' with
      | atom b =>
          simp only [number, Formula.atom.injEq] at e
          congr 1
          cases a with
          | eq s t => cases b <;> simp_all [numberAtom, numberTerm_id]
          | ord o s t => cases b <;> simp_all [numberAtom, numberTerm_id]
          | rel P ts =>
              cases b with
              | rel P' ts' =>
                  simp only [numberAtom, Atom.rel.injEq, hts] at e
                  obtain ⟨e1, rfl⟩ := e
                  cases P with
                  | sub θ => exact absurd rfl (h θ ts)
                  | old P =>
                      cases P' with
                      | sub θ => exact absurd rfl (h' θ ts)
                      | old P' => simp only [oldN] at e1; rw [hg e1]
              | _ => simp [numberAtom] at e
      | _ => simp_all [number, OldPlain]
  | neg φ ih =>
      intro h ψ' h' e
      cases ψ' with
      | neg φ' => simp only [number, Formula.neg.injEq] at e; rw [ih h φ' h' e]
      | _ => simp_all [number, OldPlain]
  | and φ ψ ih₁ ih₂ =>
      intro h ψ' h' e
      cases ψ' with
      | and φ' ψ'' =>
          simp only [number, Formula.and.injEq] at e
          rw [ih₁ h.1 φ' h'.1 e.1, ih₂ h.2 ψ'' h'.2 e.2]
      | _ => simp_all [number, OldPlain]
  | or φ ψ ih₁ ih₂ =>
      intro h ψ' h' e
      cases ψ' with
      | or φ' ψ'' =>
          simp only [number, Formula.or.injEq] at e
          rw [ih₁ h.1 φ' h'.1 e.1, ih₂ h.2 ψ'' h'.2 e.2]
      | _ => simp_all [number, OldPlain]
  | ex v φ ih =>
      intro h ψ' h' e
      cases ψ' with
      | ex v' φ' => simp only [number, Formula.ex.injEq] at e; rw [e.1, ih h φ' h' e.2]
      | _ => simp_all [number, OldPlain]
  | all v φ _ => exact fun h => h.elim
  | exGe n v φ _ => exact fun h => h.elim

/-- The numbering `fS g` is injective on the good names if `g` is injective. -/
theorem fS_injOn (g : ν → ℕ) (hg : Function.Injective g) :
    Set.InjOn (fS g) {n | Good n} := by
  rintro n (⟨P, rfl⟩ | ⟨v, ψ, hψ, rfl⟩) n' (⟨P', rfl⟩ | ⟨v', ψ', hψ', rfl⟩) e
  · simp only [fS] at e
    have : g P = g P' := by omega
    rw [hg this]
  · rw [fS, fS_sub g v' ψ' hψ'] at e; omega
  · rw [fS, fS_sub g v ψ hψ] at e; omega
  · rw [fS_sub g v ψ hψ, fS_sub g v' ψ' hψ'] at e
    have e' := nNum_injective (show nNum (.ex v (number (oldN g) id ψ)) =
      nNum (.ex v' (number (oldN g) id ψ')) by omega)
    simp only [Formula.ex.injEq] at e'
    rw [e'.1, number_oldN_inj g hg ψ hψ ψ' hψ' e'.2]

/-- The result of `qe` on a formula with old names has good names, and so do the pairs set
aside and their fresh names. -/
theorem good_qe (ψ : Formula (Name ν ℕ) ℕ) (h : OldPlain ψ) :
    AllGood (qe ψ).1 ∧ ∀ p ∈ (qe ψ).2, AllGood p.2 ∧ Good (Name.sub (.ex p.1 p.2)) := by
  induction ψ with
  | verum => exact ⟨fun P ts hm => by simp [qe, Formula.atoms] at hm, by simp [qe]⟩
  | atom a =>
      refine ⟨fun P ts hm => ?_, by simp [qe]⟩
      simp only [qe, Formula.atoms, Set.mem_singleton_iff] at hm
      subst hm
      cases P with
      | old P => exact Or.inl ⟨P, rfl⟩
      | sub θ => exact absurd rfl (h θ ts)
  | neg φ ih => simpa [qe, AllGood, Formula.atoms] using ih h
  | and φ ψ ih₁ ih₂ =>
      obtain ⟨h1, h2⟩ := ih₁ h.1
      obtain ⟨h3, h4⟩ := ih₂ h.2
      refine ⟨fun P ts hm => ?_, fun p hp => ?_⟩
      · simp only [qe, Formula.atoms, Set.mem_union] at hm
        exact hm.elim (h1 P ts) (h3 P ts)
      · simp only [qe, List.mem_append] at hp
        exact hp.elim (h4 p) (h2 p)
  | or φ ψ ih₁ ih₂ =>
      obtain ⟨h1, h2⟩ := ih₁ h.1
      obtain ⟨h3, h4⟩ := ih₂ h.2
      refine ⟨fun P ts hm => ?_, fun p hp => ?_⟩
      · simp only [qe, Formula.atoms, Set.mem_union] at hm
        exact hm.elim (h1 P ts) (h3 P ts)
      · simp only [qe, List.mem_append] at hp
        exact hp.elim (h4 p) (h2 p)
  | ex v φ ih =>
      obtain ⟨h1, h2⟩ := ih h
      have hg : Good (Name.sub (.ex v (qe φ).1) : Name ν ℕ) := Or.inr ⟨v, φ, h, rfl⟩
      refine ⟨fun P ts hm => ?_, fun p hp => ?_⟩
      · simp only [qe, frQ, Lax238815.QuantifierElimination.fresh, Formula.rel, Formula.atoms,
          Set.mem_singleton_iff, Atom.rel.injEq] at hm
        rw [hm.1]
        exact hg
      · simp only [qe, List.mem_append, List.mem_singleton] at hp
        rcases hp with hp | rfl
        · exact h2 p hp
        · exact ⟨h1, hg⟩
  | all v φ _ => exact h.elim
  | exGe n v φ _ => exact h.elim

end

section
variable {μ : Type}

/-- Swapping the variables keeps the predicate names. -/
theorem rel_swap {P : μ} {ts : List (Term ℕ)} (ψ : Formula μ ℕ)
    (h : Atom.rel P ts ∈ (swap ψ).atoms) : ∃ ts', Atom.rel P ts' ∈ ψ.atoms := by
  induction ψ with
  | atom a =>
      cases a <;> simp [swap, swapAtom, Formula.atoms] at h
      exact ⟨_, by simp only [Formula.atoms, h.1]; rfl⟩
  | _ => simp_all [swap, Formula.atoms] <;> aesop

/-- Replacing `y` by `x` keeps the predicate names. -/
theorem rel_diag {P : μ} {ts : List (Term ℕ)} (ψ : Formula μ ℕ)
    (h : Atom.rel P ts ∈ (diag ψ).atoms) : ∃ ts', Atom.rel P ts' ∈ ψ.atoms := by
  induction ψ with
  | atom a =>
      cases a <;> simp [diag, diagAtom, Formula.atoms] at h
      exact ⟨_, by simp only [Formula.atoms, h.1]; rfl⟩
  | ex v φ _ => exact ⟨ts, by simpa [diag, Formula.atoms] using h⟩
  | all v φ _ => exact ⟨ts, by simpa [diag, Formula.atoms] using h⟩
  | exGe n v φ _ => exact ⟨ts, by simpa [diag, Formula.atoms] using h⟩
  | _ => simp_all [diag, Formula.atoms] <;> aesop

/-- Renaming the variables keeps the predicate names. -/
theorem rel_rename {P : μ} {ts : List (Term ℕ)} (v : Var) (ψ : Formula μ ℕ)
    (h : Atom.rel P ts ∈ (rename v ψ).atoms) : ∃ ts', Atom.rel P ts' ∈ ψ.atoms := by
  cases v
  · exact rel_swap ψ h
  · exact ⟨ts, h⟩

end

/-- The predicate names of the output of Step 4 on a formula with old names are good. -/
theorem good_output {ν : Type} (ψ : Formula (Name ν ℕ) ℕ) (h : OldPlain ψ) (P : Name ν ℕ)
    (n : ℕ) (hP : (P, n) ∈ (scott (chi (qe ψ).1 (qe ψ).2) (chis (qe ψ).2)).preds) : Good P := by
  obtain ⟨h1, h2⟩ := good_qe ψ h
  obtain ⟨ts, hm, -⟩ := hP
  have hp : ∀ p ∈ (qe ψ).2, ∀ ts, Atom.rel P ts ∈ (Formula.imp p.2 (frQ p.1 p.2)).atoms ∨
      Atom.rel P ts ∈ (Formula.imp (frQ p.1 p.2) p.2).atoms → Good P := by
    intro p hp ts hm
    obtain ⟨g1, g2⟩ := h2 p hp
    simp only [Formula.imp, Formula.atoms, frQ, Lax238815.QuantifierElimination.fresh,
      Formula.rel, Set.mem_union, Set.mem_singleton_iff, Atom.rel.injEq] at hm
    rcases hm with (hm | hm) | (hm | hm)
    · exact g1 P ts hm
    · rw [hm.1]; exact g2
    · rw [hm.1]; exact g2
    · exact g1 P ts hm
  simp only [scott, Formula.atoms, Set.mem_union, mem_atoms_bigAnd, List.mem_ofFn] at hm
  rcases hm with hm | ⟨σ, ⟨i, rfl⟩, hm⟩
  · simp only [chi, mem_atoms_bigAnd, List.mem_cons, List.mem_map] at hm
    obtain ⟨σ, hσ | ⟨p, hp', rfl⟩, hm⟩ := hm
    · subst hσ; exact h1 P ts hm
    · obtain ⟨ts', hm'⟩ := rel_rename _ _ hm
      exact hp p hp' ts' (Or.inl hm')
  · simp only [Formula.atoms, Set.mem_union, Formula.eq] at hm
    rcases hm with hm | hm
    · simp at hm
    · simp only [chis] at hm
      split_ifs at hm with hi
      · simp only [distinct, Formula.atoms, Set.mem_union] at hm
        rcases hm with hm | hm
        · obtain ⟨ts', hm'⟩ := rel_diag _ hm
          obtain ⟨ts'', hm''⟩ := rel_rename _ _ hm'
          exact hp _ (List.getElem_mem hi) ts'' (Or.inr hm'')
        · obtain ⟨ts', hm'⟩ := rel_rename _ _ hm
          exact hp _ (List.getElem_mem hi) ts' (Or.inr hm')
      · simp [Formula.atoms] at hm

/-- Step 4 and the numbering of its names on a formula free of counting quantifiers, for an
injective numbering `g` of the names of the input: an output whose numbered form is `outN` of
`qB` on the numbered input. -/
theorem step4_formula {ν : Type} (g : ν → ℕ) (hg : Function.Injective g) (φ : Formula ν ℕ)
    (h : φ.CountingFree) : ∃ (φ₄ : Formula (Name ν ℕ) ℕ) (f : Name ν ℕ → ℕ),
      Scott.QuantOutput φ φ₄ ∧ Set.InjOn f {P | ∃ n, (P, n) ∈ φ₄.preds} ∧
        number f id φ₄ = outN (qB (number g id φ)) := by
  refine ⟨_, fS g, ⟨_, _, run_start φ h, rfl⟩, fun P hP P' hP' e => ?_, ?_⟩
  · obtain ⟨n, hn⟩ := hP
    obtain ⟨n', hn'⟩ := hP'
    exact fS_injOn g hg (good_output _ (oldPlain_start φ h) P n hn)
      (good_output _ (oldPlain_start φ h) P' n' hn') e
  · obtain ⟨h1, h2⟩ := qe_number g φ h
    rw [number_scottN, h1, h2]

/-! ### Step 4 on tokens: the stack machine -/

/-- A cell of the stack of Step 4: a token, or a marker; `false` ends the first part of an
entry, `true` the entry. -/
abbrev Cell := Token ⊕ Bool

/-- The marker that ends an entry. -/
def isEnd : Cell → Bool
  | .inr true => true
  | _ => false

/-- The marker that ends the first part of an entry. -/
def isMid : Cell → Bool
  | .inr false => true
  | _ => false

/-- An entry with the two parts `A` and `B`. -/
def encE (A B : List Token) : List Cell :=
  A.map Sum.inl ++ Sum.inr false :: (B.map Sum.inl ++ [Sum.inr true])

/-- The top entry of a stack, without its end marker. -/
def topE (st : List Cell) : List Cell := beforeSep isEnd st

/-- A stack without its top entry. -/
def restE (st : List Cell) : List Cell := afterSep isEnd st

/-- The first part of an entry. -/
def fstE (e : List Cell) : List Token := lefts (beforeSep isMid e)

/-- The second part of an entry. -/
def sndE (e : List Cell) : List Token := lefts (afterSep isMid e)

/-- No token cell is a marker of an entry's end. -/
theorem isEnd_map (A : List Token) : ∀ x ∈ A.map (Sum.inl : Token → Cell), isEnd x = false := by
  intro x hx
  obtain ⟨a, _, rfl⟩ := List.mem_map.1 hx
  rfl

/-- No token cell is a middle marker. -/
theorem isMid_map (A : List Token) : ∀ x ∈ A.map (Sum.inl : Token → Cell), isMid x = false := by
  intro x hx
  obtain ⟨a, _, rfl⟩ := List.mem_map.1 hx
  rfl

/-- The top entry of a stack with a pushed entry. -/
@[simp] theorem topE_encE (A B : List Token) (st : List Cell) :
    topE (encE A B ++ st) = A.map Sum.inl ++ Sum.inr false :: B.map Sum.inl := by
  have h : encE A B ++ st = (A.map Sum.inl ++ Sum.inr false :: B.map Sum.inl) ++
      Sum.inr true :: st := by simp [encE]
  rw [topE, h]
  refine beforeSep_append_cons _ (fun x hx => ?_) rfl
  simp only [List.mem_append, List.mem_cons] at hx
  rcases hx with hx | rfl | hx
  · exact isEnd_map A x hx
  · rfl
  · exact isEnd_map B x hx

/-- The rest of a stack with a pushed entry. -/
@[simp] theorem restE_encE (A B : List Token) (st : List Cell) :
    restE (encE A B ++ st) = st := by
  have h : encE A B ++ st = (A.map Sum.inl ++ Sum.inr false :: B.map Sum.inl) ++
      Sum.inr true :: st := by simp [encE]
  rw [restE, h]
  refine afterSep_append_cons _ (fun x hx => ?_) rfl
  simp only [List.mem_append, List.mem_cons] at hx
  rcases hx with hx | rfl | hx
  · exact isEnd_map A x hx
  · rfl
  · exact isEnd_map B x hx

/-- The first part of an entry. -/
@[simp] theorem fstE_encE (A B : List Token) :
    fstE (A.map Sum.inl ++ Sum.inr false :: B.map Sum.inl) = A := by
  rw [fstE, beforeSep_append_cons _ (isMid_map A) rfl]
  simp

/-- The second part of an entry. -/
@[simp] theorem sndE_encE (A B : List Token) :
    sndE (A.map Sum.inl ++ Sum.inr false :: B.map Sum.inl) = B := by
  rw [sndE, afterSep_append_cons _ (isMid_map A) rfl]
  simp

/-- The first part of an entry with one token and an empty second part. -/
@[simp] theorem fstE_single (t : Token) : fstE [Sum.inl t, Sum.inr false] = [t] := rfl

/-- The variable token swapped with the other one. -/
def swapT : Token → Token
  | .x => .y
  | .y => .x
  | t => t

/-- The variable token `y` replaced by `x`. -/
def diagT : Token → Token
  | .y => .x
  | t => t

/-- The tokens of the fresh atom for `∃v α`, from the token of `v` and the tokens of `α`. -/
def freshT (V A : List Token) : List Token :=
  [Token.rel, Token.zero] ++ ((Token.ex :: V ++ A).flatMap Token.bits).map CodeFacts.digit ++
    [Token.one, Token.stop] ++ V.map swapT ++ [Token.stop]

/-- The tokens of the fresh atom for `∃v α`. -/
theorem tokens_frN (v : Var) (α : Formula ℕ ℕ) :
    tokens (frN v α) = freshT [varToken v] (tokens α) := by
  set bs := (tokens (Formula.ex v α)).flatMap Token.bits with hbs
  have h1 : Nat.bits (nNum (.ex v α)) = bs ++ [true] := bits_binValue_append_true _
  have h0 : nNum (.ex v α) ≠ 0 := by
    intro h
    rw [h] at h1
    simp at h1
  have h2 : Nat.bits (2 * nNum (.ex v α)) = false :: (bs ++ [true]) := by
    have := bits_bit false (nNum (.ex v α)) (fun h => absurd h h0)
    simpa [h1] using this
  simp only [frN, Formula.rel, tokens, atomTokens, numTokens, h2, List.flatMap_cons,
    List.flatMap_nil, termTokens, freshT, hbs, tokens, List.map_cons, List.map_append,
    List.map_nil]
  have hd : CodeFacts.digit = fun b => if b = true then Token.one else Token.zero := by
    funext b; cases b <;> rfl
  cases v <;> simp [varToken, swapT, other, hd]

/-- The operations of the stack machine of Step 4, chosen by the first letter of a lexeme. -/
inductive QOp
  | push
  | rel
  | var
  | neg
  | and
  | or
  | ex
  | all
  | skip
  deriving DecidableEq

/-- The operations of the stack machine form a finite type. -/
instance : Fintype QOp :=
  ⟨{.push, .rel, .var, .neg, .and, .or, .ex, .all, .skip}, by intro x; cases x <;> simp⟩

/-- The operation for the first letter of a lexeme. -/
def qop : Option Sym → QOp
  | some (.inl .verum) => .push
  | some (.inl .eq) => .push
  | some (.inl .le) => .push
  | some (.inl .succ) => .push
  | some (.inl .rel) => .rel
  | some (.inl .x) => .var
  | some (.inl .y) => .var
  | some (.inl .neg) => .neg
  | some (.inl .and) => .and
  | some (.inl .or) => .or
  | some (.inl .ex) => .ex
  | some (.inl .all) => .all
  | _ => .skip

/-- An operation on the stack, with the tokens `L` of the lexeme. -/
def stkOp : QOp → List Token → List Cell → List Cell
  | .push, L, st => encE L L ++ st
  | .rel, L, st => encE L (Token.rel :: Token.one :: L.tail) ++ st
  | .var, L, st => encE L [] ++ st
  | .neg, _, st => encE (Token.neg :: fstE (topE st)) (Token.neg :: sndE (topE st)) ++ restE st
  | .and, _, st => encE (Token.and :: (fstE (topE st) ++ fstE (topE (restE st))))
      (Token.and :: (sndE (topE st) ++ sndE (topE (restE st)))) ++ restE (restE st)
  | .or, _, st => encE (Token.or :: (fstE (topE st) ++ fstE (topE (restE st))))
      (Token.or :: (sndE (topE st) ++ sndE (topE (restE st)))) ++ restE (restE st)
  | .ex, _, st => encE (Token.ex :: (fstE (topE st) ++ fstE (topE (restE st))))
      (freshT (fstE (topE st)) (fstE (topE (restE st)))) ++ restE (restE st)
  | .all, _, st => encE (Token.neg :: Token.ex :: (fstE (topE st) ++
        Token.neg :: fstE (topE (restE st))))
      (Token.neg :: freshT (fstE (topE st)) (Token.neg :: fstE (topE (restE st)))) ++
        restE (restE st)
  | .skip, _, st => st

/-- The entry set aside by an operation, read from the stack before it. -/
def addOp : QOp → List Cell → List Cell
  | .ex, st => encE (fstE (topE st) ++ fstE (topE (restE st))) (sndE (topE (restE st)))
  | .all, st => encE (fstE (topE st) ++ Token.neg :: fstE (topE (restE st)))
      (Token.neg :: sndE (topE (restE st)))
  | _, _ => []

/-- One step of the stack machine at a reversed lexeme: the stack in letters of the first
kind, the entries set aside in letters of the second kind. -/
def qStep (u : List Sym) (s : List (Cell ⊕ Cell)) : List (Cell ⊕ Cell) :=
  (stkOp (qop u.reverse.head?) (lefts u.reverse) (lefts s)).map Sum.inl ++
    (rights s ++ addOp (qop u.reverse.head?) (lefts s)).map Sum.inr

/-- One step of the stack machine at a lexeme. -/
theorem qStep_eq (l : List Sym) (st LL : List Cell) :
    qStep l.reverse (st.map Sum.inl ++ LL.map Sum.inr) =
      (stkOp (qop l.head?) (lefts l) st).map Sum.inl ++
        (LL ++ addOp (qop l.head?) st).map Sum.inr := by
  simp [qStep]

/-! ### Step 4 on the numbered input: the pairs set aside with their formulas `α` -/

/-- The pairs set aside by `qB`, each with the formula `α` of its fresh atom `P_{∃v α}`. -/
def qL : Formula ℕ ℕ → List (Var × Formula ℕ ℕ × Formula ℕ ℕ)
  | .verum => []
  | .atom _ => []
  | .neg φ => qL φ
  | .and φ ψ => qL ψ ++ qL φ
  | .or φ ψ => qL ψ ++ qL φ
  | .ex v φ => qL φ ++ [(v, qA φ, (qB φ).1)]
  | .all v φ => qL φ ++ [(v, .neg (qA φ), .neg (qB φ).1)]
  | .exGe _ _ _ => []

/-- The pairs set aside by `qB`, from `qL`. -/
theorem qB_snd (τ : Formula ℕ ℕ) :
    (qB τ).2 = (qL τ).map (fun t => (t.1, t.2.2, frN t.1 t.2.1)) := by
  induction τ <;> simp_all [qB, qL]

/-- The entry set aside for a pair of `qL`. -/
def encL (t : Var × Formula ℕ ℕ × Formula ℕ ℕ) : List Cell :=
  encE (varToken t.1 :: tokens t.2.1) (tokens t.2.2)

/-- The length of an entry. -/
theorem length_encE (A B : List Token) : (encE A B).length = A.length + B.length + 2 := by
  simp [encE]; omega

/-- The numbered input read with `¬∃¬` is at most twice as long. -/
theorem length_qA (τ : Formula ℕ ℕ) : (tokens (qA τ)).length ≤ 2 * (tokens τ).length := by
  induction τ with
  | atom a => have := one_le_length_atomTokens a; simp [qA, tokens]; omega
  | _ => simp_all [qA, tokens] <;> omega

/-- The tokens of a fresh atom. -/
theorem length_freshT (V A : List Token) :
    (freshT V A).length = 5 * (V.length + A.length + 1) + 5 + V.length := by
  simp only [freshT, List.length_append, List.length_map, length_bits, List.length_cons,
    List.length_nil]
  simp
  omega
/-- The tokens of an atom with its name `P` replaced by `2P + 1`. -/
theorem atomTokens_odd (P : ℕ) (ts : List (Term ℕ)) :
    atomTokens (oddA (.rel P ts)) = Token.rel :: Token.one :: (atomTokens (.rel P ts)).tail := by
  have h := bits_bit true P (fun _ => rfl)
  simp only [Bool.toNat_true] at h
  simp [oddA, atomTokens, numTokens]

/-- A formula has at least one token. -/
theorem length_tokens_pos (τ : Formula ℕ ℕ) : 1 ≤ (tokens τ).length := by
  cases τ with
  | atom a => exact one_le_length_atomTokens a
  | _ => simp [tokens]

/-- The result of `qB` is at most eleven times as long as the formula. -/
theorem length_qB (τ : Formula ℕ ℕ) : (tokens (qB τ).1).length ≤ 11 * (tokens τ).length := by
  induction τ with
  | verum => simp [qB, tokens]
  | atom a =>
      have := one_le_length_atomTokens a
      cases a with
      | rel P ts =>
          simp only [qB, tokens, atomTokens_odd, List.length_cons, List.length_tail]
          omega
      | _ => simp only [qB, oddA, tokens]; omega
  | neg φ ih => simp only [qB, tokens, List.length_cons]; omega
  | and φ ψ ih₁ ih₂ => simp only [qB, tokens, List.length_cons, List.length_append]; omega
  | or φ ψ ih₁ ih₂ => simp only [qB, tokens, List.length_cons, List.length_append]; omega
  | ex v φ _ih =>
      have := length_qA φ
      simp only [qB, tokens_frN, length_freshT, tokens, List.length_cons, List.length_nil]
      omega
  | all v φ _ih =>
      have := length_qA φ
      simp only [qB, tokens, tokens_frN, length_freshT, List.length_cons, List.length_nil]
      omega
  | exGe n v φ _ih => simp [qB, tokens]; omega

/-- The entries set aside for a formula are at most quadratic in its length. -/
theorem length_qL (τ : Formula ℕ ℕ) :
    ((qL τ).flatMap encL).length ≤ 20 * (tokens τ).length * (tokens τ).length := by
  induction τ with
  | verum => simp [qL]
  | atom a => simp [qL]
  | neg φ ih =>
      simp only [qL, tokens, List.length_cons]
      nlinarith
  | and φ ψ ih₁ ih₂ =>
      simp only [qL, tokens, List.length_cons, List.length_append, List.flatMap_append]
      nlinarith
  | or φ ψ ih₁ ih₂ =>
      simp only [qL, tokens, List.length_cons, List.length_append, List.flatMap_append]
      nlinarith
  | ex v φ ih =>
      have h1 := length_qA φ
      have h2 := length_qB φ
      simp only [qL, tokens, List.length_cons, List.flatMap_append, List.length_append,
        List.flatMap_cons, List.flatMap_nil, encL, length_encE, List.append_nil]
      nlinarith
  | all v φ ih =>
      have h1 := length_qA φ
      have h2 := length_qB φ
      simp only [qL, tokens, List.length_cons, List.flatMap_append, List.length_append,
        List.flatMap_cons, List.flatMap_nil, encL, length_encE, List.append_nil]
      nlinarith
  | exGe n v φ _ih => simp [qL]

/-- The stack machine of Step 4 on the lexemes of a formula without counting quantifiers
pushes the entry of the formula and sets aside its entries, within the budget. -/
theorem q_formula (τ : Formula ℕ ℕ) (hτ : τ.CountingFree) (st LL : List Cell) (M : ℕ)
    (hM : st.length + LL.length + 20 * (tokens τ).length * (tokens τ).length +
      15 * (tokens τ).length ≤ M) :
    Within (fun s u => qStep u s) ((lexemes τ).reverse.map List.reverse)
        (st.map Sum.inl ++ LL.map Sum.inr) M ∧
      ((lexemes τ).reverse.map List.reverse).foldl (fun s u => qStep u s)
        (st.map Sum.inl ++ LL.map Sum.inr) =
        (encE (tokens (qA τ)) (tokens (qB τ).1) ++ st).map Sum.inl ++
          (LL ++ (qL τ).flatMap encL).map Sum.inr := by
  have hlen : ∀ (st LL : List Cell), (st.map Sum.inl ++ LL.map Sum.inr :
      List (Cell ⊕ Cell)).length = st.length + LL.length := fun st LL => by simp
  have one : ∀ (l : List Sym) (st LL st' LL' : List Cell),
      stkOp (qop l.head?) (lefts l) st = st' → LL ++ addOp (qop l.head?) st = LL' →
      st.length + LL.length ≤ M → st'.length + LL'.length ≤ M →
      Within (fun s u => qStep u s) [l.reverse] (st.map Sum.inl ++ LL.map Sum.inr) M ∧
        [l.reverse].foldl (fun s u => qStep u s) (st.map Sum.inl ++ LL.map Sum.inr) =
          st'.map Sum.inl ++ LL'.map Sum.inr := by
    intro l st LL st' LL' h1 h2 hM hM'
    refine ⟨within_single (by rw [hlen]; omega) ?_, ?_⟩
    · rw [qStep_eq, h1, h2, hlen]; omega
    · simp only [List.foldl_cons, List.foldl_nil, qStep_eq, h1, h2]
  have two : ∀ (L₁ L₂ : List (List Sym)) (x y z : List (Cell ⊕ Cell)),
      Within (fun s u => qStep u s) L₁ x M → L₁.foldl (fun s u => qStep u s) x = y →
      Within (fun s u => qStep u s) L₂ y M → L₂.foldl (fun s u => qStep u s) y = z →
      Within (fun s u => qStep u s) (L₁ ++ L₂) x M ∧
        (L₁ ++ L₂).foldl (fun s u => qStep u s) x = z := by
    intro L₁ L₂ x y z h1 h2 h3 h4
    exact ⟨within_append h1 (h2 ▸ h3), by rw [List.foldl_append, h2, h4]⟩
  have fin : ∀ σ : Formula ℕ ℕ, (encE (tokens (qA σ)) (tokens (qB σ).1)).length +
      ((qL σ).flatMap encL).length ≤
        20 * (tokens σ).length * (tokens σ).length + 15 * (tokens σ).length := by
    intro σ
    have h1 := length_qL σ
    have h2 := length_qA σ
    have h3 := length_qB σ
    have h4 := length_tokens_pos σ
    rw [length_encE]
    nlinarith
  induction τ generalizing st LL with
  | verum =>
      have hend := fin .verum
      simp only [lexemes, List.reverse_singleton, List.map_cons, List.map_nil]
      exact one [.inl .verum] st LL (encE (tokens (qA .verum)) (tokens (qB .verum).1) ++ st)
        (LL ++ (qL .verum).flatMap encL) (by simp [qop, stkOp, qA, qB, tokens])
        (by simp [addOp, qop, qL]) (by omega) (by simp only [List.length_append]; omega)
  | atom a =>
      have hend := fin (.atom a)
      simp only [lexemes, List.reverse_singleton, List.map_cons, List.map_nil]
      refine one (atomLex a) st LL (encE (tokens (qA (.atom a))) (tokens (qB (.atom a)).1) ++ st)
        (LL ++ (qL (.atom a)).flatMap encL) ?_ ?_ (by omega)
        (by simp only [List.length_append]; omega)
      · rw [lefts_atomLex]
        cases a with
        | eq s t => simp [atomLex, atomPieces, withMk, qop, stkOp, qA, qB, oddA, tokens]
        | ord o s t =>
            cases o <;> simp [atomLex, atomPieces, withMk, qop, stkOp, qA, qB, oddA, tokens,
              atomTokens, ordTokens]
        | rel P ts =>
            simp [atomLex, atomPieces, withMk, qop, stkOp, qA, qB, tokens, atomTokens_odd]
      · cases a with
        | eq s t => simp [atomLex, atomPieces, withMk, qop, addOp, qL]
        | ord o s t => cases o <;> simp [atomLex, atomPieces, withMk, qop, addOp, qL, ordTokens]
        | rel P ts => simp [atomLex, atomPieces, withMk, qop, addOp, qL]
  | neg φ ih =>
      have hn : (tokens (Formula.neg φ)).length = (tokens φ).length + 1 := by simp [tokens]
      have f1 := fin φ
      have f2 := fin (.neg φ)
      rw [hn] at hM f2
      have hW : 20 * ((tokens φ).length + 1) * ((tokens φ).length + 1) =
          20 * (tokens φ).length * (tokens φ).length + 40 * (tokens φ).length + 20 := by ring
      obtain ⟨h1, h2⟩ := ih hτ st LL (by omega)
      rw [show (lexemes (Formula.neg φ)).reverse.map List.reverse =
        (lexemes φ).reverse.map List.reverse ++ [[.inl .neg]] by simp [lexemes]]
      have h5 := one [.inl .neg] (encE (tokens (qA φ)) (tokens (qB φ).1) ++ st)
        (LL ++ (qL φ).flatMap encL)
        (encE (tokens (qA (.neg φ))) (tokens (qB (.neg φ)).1) ++ st)
        (LL ++ (qL (.neg φ)).flatMap encL) (by simp [qop, stkOp, qA, qB, tokens])
        (by simp [qop, addOp, qL]) (by simp only [List.length_append]; omega)
        (by simp only [List.length_append]; omega)
      simp only [List.reverse_singleton] at h5
      exact two _ _ _ _ _ h1 h2 h5.1 h5.2
  | and φ ψ ih₁ ih₂ =>
      have hn : (tokens (Formula.and φ ψ)).length = (tokens φ).length + (tokens ψ).length + 1 := by
        simp only [tokens, List.length_cons, List.length_append]
      have f1 := fin φ
      have f2 := fin ψ
      have f3 := fin (.and φ ψ)
      rw [hn] at hM f3
      have hW : 20 * ((tokens φ).length + (tokens ψ).length + 1) *
          ((tokens φ).length + (tokens ψ).length + 1) ≥
          20 * (tokens φ).length * (tokens φ).length +
            20 * (tokens ψ).length * (tokens ψ).length := by nlinarith
      obtain ⟨h1, h2⟩ := ih₂ hτ.2 st LL (by omega)
      obtain ⟨h3, h4⟩ := ih₁ hτ.1 (encE (tokens (qA ψ)) (tokens (qB ψ).1) ++ st)
        (LL ++ (qL ψ).flatMap encL) (by simp only [List.length_append]; omega)
      rw [show (lexemes (Formula.and φ ψ)).reverse.map List.reverse =
        (lexemes ψ).reverse.map List.reverse ++ ((lexemes φ).reverse.map List.reverse ++
          [[.inl .and]]) by simp [lexemes]]
      have h5 := one [.inl .and]
        (encE (tokens (qA φ)) (tokens (qB φ).1) ++ (encE (tokens (qA ψ)) (tokens (qB ψ).1) ++ st))
        ((LL ++ (qL ψ).flatMap encL) ++ (qL φ).flatMap encL)
        (encE (tokens (qA (.and φ ψ))) (tokens (qB (.and φ ψ)).1) ++ st)
        (LL ++ (qL (.and φ ψ)).flatMap encL) (by simp [qop, stkOp, qA, qB, tokens])
        (by simp [qop, addOp, qL]) (by simp only [List.length_append]; omega)
        (by simp only [List.length_append]; omega)
      simp only [List.reverse_singleton] at h5
      obtain ⟨h6, h7⟩ := two _ _ _ _ _ h3 h4 h5.1 h5.2
      exact two _ _ _ _ _ h1 h2 h6 h7
  | or φ ψ ih₁ ih₂ =>
      have hn : (tokens (Formula.or φ ψ)).length = (tokens φ).length + (tokens ψ).length + 1 := by
        simp only [tokens, List.length_cons, List.length_append]
      have f1 := fin φ
      have f2 := fin ψ
      have f3 := fin (.or φ ψ)
      rw [hn] at hM f3
      have hW : 20 * ((tokens φ).length + (tokens ψ).length + 1) *
          ((tokens φ).length + (tokens ψ).length + 1) ≥
          20 * (tokens φ).length * (tokens φ).length +
            20 * (tokens ψ).length * (tokens ψ).length := by nlinarith
      obtain ⟨h1, h2⟩ := ih₂ hτ.2 st LL (by omega)
      obtain ⟨h3, h4⟩ := ih₁ hτ.1 (encE (tokens (qA ψ)) (tokens (qB ψ).1) ++ st)
        (LL ++ (qL ψ).flatMap encL) (by simp only [List.length_append]; omega)
      rw [show (lexemes (Formula.or φ ψ)).reverse.map List.reverse =
        (lexemes ψ).reverse.map List.reverse ++ ((lexemes φ).reverse.map List.reverse ++
          [[.inl .or]]) by simp [lexemes]]
      have h5 := one [.inl .or]
        (encE (tokens (qA φ)) (tokens (qB φ).1) ++ (encE (tokens (qA ψ)) (tokens (qB ψ).1) ++ st))
        ((LL ++ (qL ψ).flatMap encL) ++ (qL φ).flatMap encL)
        (encE (tokens (qA (.or φ ψ))) (tokens (qB (.or φ ψ)).1) ++ st)
        (LL ++ (qL (.or φ ψ)).flatMap encL) (by simp [qop, stkOp, qA, qB, tokens])
        (by simp [qop, addOp, qL]) (by simp only [List.length_append]; omega)
        (by simp only [List.length_append]; omega)
      simp only [List.reverse_singleton] at h5
      obtain ⟨h6, h7⟩ := two _ _ _ _ _ h3 h4 h5.1 h5.2
      exact two _ _ _ _ _ h1 h2 h6 h7
  | ex v φ ih =>
      have hn : (tokens (Formula.ex v φ)).length = (tokens φ).length + 2 := by simp [tokens]
      have f1 := fin φ
      have f3 := fin (.ex v φ)
      rw [hn] at hM f3
      have hW : 20 * ((tokens φ).length + 2) * ((tokens φ).length + 2) =
          20 * (tokens φ).length * (tokens φ).length + 80 * (tokens φ).length + 80 := by ring
      obtain ⟨h1, h2⟩ := ih hτ st LL (by omega)
      rw [show (lexemes (Formula.ex v φ)).reverse.map List.reverse =
        (lexemes φ).reverse.map List.reverse ++ ([[.inl (varToken v)]] ++ [[.inl .ex]]) by
          simp [lexemes]]
      have hv := one [.inl (varToken v)] (encE (tokens (qA φ)) (tokens (qB φ).1) ++ st)
        (LL ++ (qL φ).flatMap encL)
        (encE [varToken v] [] ++ (encE (tokens (qA φ)) (tokens (qB φ).1) ++ st))
        (LL ++ (qL φ).flatMap encL) (by cases v <;> simp [qop, stkOp, varToken])
        (by cases v <;> simp [qop, addOp, varToken])
        (by simp only [List.length_append]; omega)
        (by simp only [List.length_append, show (encE [varToken v] []).length = 3 from rfl]; omega)
      have he := one [.inl .ex]
        (encE [varToken v] [] ++ (encE (tokens (qA φ)) (tokens (qB φ).1) ++ st))
        (LL ++ (qL φ).flatMap encL)
        (encE (tokens (qA (.ex v φ))) (tokens (qB (.ex v φ)).1) ++ st)
        (LL ++ (qL (.ex v φ)).flatMap encL)
        (by simp [qop, stkOp, qA, qB, tokens, tokens_frN])
        (by simp [qop, addOp, qL, encL])
        (by simp only [List.length_append, show (encE [varToken v] []).length = 3 from rfl]; omega)
        (by simp only [List.length_append]; omega)
      simp only [List.reverse_singleton] at hv he
      obtain ⟨h6, h7⟩ := two _ _ _ _ _ hv.1 hv.2 he.1 he.2
      exact two _ _ _ _ _ h1 h2 h6 h7
  | all v φ ih =>
      have hn : (tokens (Formula.all v φ)).length = (tokens φ).length + 2 := by simp [tokens]
      have f1 := fin φ
      have f3 := fin (.all v φ)
      rw [hn] at hM f3
      have hW : 20 * ((tokens φ).length + 2) * ((tokens φ).length + 2) =
          20 * (tokens φ).length * (tokens φ).length + 80 * (tokens φ).length + 80 := by ring
      obtain ⟨h1, h2⟩ := ih hτ st LL (by omega)
      rw [show (lexemes (Formula.all v φ)).reverse.map List.reverse =
        (lexemes φ).reverse.map List.reverse ++ ([[.inl (varToken v)]] ++ [[.inl .all]]) by
          simp [lexemes]]
      have hv := one [.inl (varToken v)] (encE (tokens (qA φ)) (tokens (qB φ).1) ++ st)
        (LL ++ (qL φ).flatMap encL)
        (encE [varToken v] [] ++ (encE (tokens (qA φ)) (tokens (qB φ).1) ++ st))
        (LL ++ (qL φ).flatMap encL) (by cases v <;> simp [qop, stkOp, varToken])
        (by cases v <;> simp [qop, addOp, varToken])
        (by simp only [List.length_append]; omega)
        (by simp only [List.length_append, show (encE [varToken v] []).length = 3 from rfl]; omega)
      have he := one [.inl .all]
        (encE [varToken v] [] ++ (encE (tokens (qA φ)) (tokens (qB φ).1) ++ st))
        (LL ++ (qL φ).flatMap encL)
        (encE (tokens (qA (.all v φ))) (tokens (qB (.all v φ)).1) ++ st)
        (LL ++ (qL (.all v φ)).flatMap encL)
        (by simp [qop, stkOp, qA, qB, tokens, tokens_frN])
        (by simp [qop, addOp, qL, encL, tokens])
        (by simp only [List.length_append, show (encE [varToken v] []).length = 3 from rfl]; omega)
        (by simp only [List.length_append]; omega)
      simp only [List.reverse_singleton] at hv he
      obtain ⟨h6, h7⟩ := two _ _ _ _ _ hv.1 hv.2 he.1 he.2
      exact two _ _ _ _ _ h1 h2 h6 h7
  | exGe n v φ _ => exact hτ.elim

/-! ### Step 4 on tokens: writing the output -/

/-- A map of tokens that fixes the digit tokens and `stop` fixes the tokens of a number. -/
theorem map_numTokens (f : Token → Token) (h0 : f Token.zero = Token.zero)
    (h1 : f Token.one = Token.one) (hs : f Token.stop = Token.stop) (n : ℕ) :
    (numTokens n).map f = numTokens n := by
  simp only [numTokens, List.map_append, List.map_map, List.map_cons, List.map_nil, hs]
  congr 1
  refine List.map_congr_left fun b _ => ?_
  cases b <;> simp [h0, h1]

/-- The tokens of a formula with the variables swapped. -/
theorem tokens_swap (ψ : Formula ℕ ℕ) : tokens (swap ψ) = (tokens ψ).map swapT := by
  have hn := map_numTokens swapT rfl rfl rfl
  have ht : ∀ t : Term ℕ, termTokens (swapTerm t) = (termTokens t).map swapT := by
    intro t
    cases t with
    | var v => cases v <;> rfl
    | const c => simp [swapTerm, termTokens, hn, swapT]
  have hts : ∀ ts : List (Term ℕ), (ts.map swapTerm).flatMap termTokens =
      (ts.flatMap termTokens).map swapT := by
    intro ts
    induction ts with
    | nil => rfl
    | cons t ts ih => simp [ht, ih]
  have hv : ∀ v : Var, varToken (other v) = swapT (varToken v) := fun v => by cases v <;> rfl
  induction ψ with
  | atom a =>
      cases a with
      | eq s t => simp [swap, swapAtom, tokens, atomTokens, ht, swapT]
      | ord o s t =>
          cases o <;> simp [swap, swapAtom, tokens, atomTokens, ordTokens, ht, hn, swapT]
      | rel P ts => simp [swap, swapAtom, tokens, atomTokens, hts, hn, swapT]
  | exGe n v φ ih => simp [swap, tokens, ih, hv, hn, swapT]
  | ex v φ ih => simp [swap, tokens, ih, hv, swapT]
  | all v φ ih => simp [swap, tokens, ih, hv, swapT]
  | _ => simp_all [swap, tokens, swapT]

/-- The tokens of a quantifier-free formula with `y` replaced by `x`. -/
theorem tokens_diag (ψ : Formula ℕ ℕ) (h : ψ.QuantifierFree) :
    tokens (diag ψ) = (tokens ψ).map diagT := by
  have hn := map_numTokens diagT rfl rfl rfl
  have ht : ∀ t : Term ℕ, termTokens (diagTerm t) = (termTokens t).map diagT := by
    intro t
    cases t with
    | var v => cases v <;> rfl
    | const c => simp [diagTerm, termTokens, hn, diagT]
  have hts : ∀ ts : List (Term ℕ), (ts.map diagTerm).flatMap termTokens =
      (ts.flatMap termTokens).map diagT := by
    intro ts
    induction ts with
    | nil => rfl
    | cons t ts ih => simp [ht, ih]
  induction ψ with
  | atom a =>
      cases a with
      | eq s t => simp [diag, diagAtom, tokens, atomTokens, ht, diagT]
      | ord o s t =>
          cases o <;> simp [diag, diagAtom, tokens, atomTokens, ordTokens, ht, hn, diagT]
      | rel P ts => simp [diag, diagAtom, tokens, atomTokens, hts, hn, diagT]
  | ex v φ _ => exact h.elim
  | all v φ _ => exact h.elim
  | exGe n v φ _ => exact h.elim
  | _ => simp_all [diag, tokens, diagT, Formula.QuantifierFree]

/-- Swapping the variables keeps a formula quantifier-free. -/
theorem qf_swap {μ : Type} (ψ : Formula μ ℕ) (h : ψ.QuantifierFree) : (swap ψ).QuantifierFree := by
  induction ψ <;> simp_all [swap, Formula.QuantifierFree]

/-- Renaming the variables keeps a formula quantifier-free. -/
theorem qf_rename {μ : Type} (v : Var) (ψ : Formula μ ℕ) (h : ψ.QuantifierFree) :
    (rename v ψ).QuantifierFree := by
  cases v
  · exact qf_swap ψ h
  · exact h

/-- The results of `qB` and the formulas `η` of `qL` are quantifier-free. -/
theorem qf_qB (τ : Formula ℕ ℕ) :
    (qB τ).1.QuantifierFree ∧ ∀ t ∈ qL τ, t.2.2.QuantifierFree := by
  induction τ with
  | verum => exact ⟨trivial, by simp [qL]⟩
  | atom a => exact ⟨trivial, by simp [qL]⟩
  | neg φ ih => exact ⟨ih.1, by simpa [qL] using ih.2⟩
  | and φ ψ ih₁ ih₂ =>
      refine ⟨⟨ih₁.1, ih₂.1⟩, fun t ht => ?_⟩
      simp only [qL, List.mem_append] at ht
      exact ht.elim (ih₂.2 t) (ih₁.2 t)
  | or φ ψ ih₁ ih₂ =>
      refine ⟨⟨ih₁.1, ih₂.1⟩, fun t ht => ?_⟩
      simp only [qL, List.mem_append] at ht
      exact ht.elim (ih₂.2 t) (ih₁.2 t)
  | ex v φ ih =>
      refine ⟨trivial, fun t ht => ?_⟩
      simp only [qL, List.mem_append, List.mem_singleton] at ht
      rcases ht with ht | rfl
      · exact ih.2 t ht
      · exact ih.1
  | all v φ ih =>
      refine ⟨trivial, fun t ht => ?_⟩
      simp only [qL, List.mem_append, List.mem_singleton] at ht
      rcases ht with ht | rfl
      · exact ih.2 t ht
      · exact ih.1
  | exGe n v φ _ => exact ⟨trivial, by simp [qL]⟩

/-- The tokens of a renamed formula, with the token of the variable `v` as a word. -/
def renameT (V w : List Token) : List Token := if V = [Token.x] then w.map swapT else w

/-- The tokens of a formula with the variables renamed. -/
theorem tokens_rename (v : Var) (ψ : Formula ℕ ℕ) :
    tokens (rename v ψ) = renameT [varToken v] (tokens ψ) := by
  cases v
  · simp [rename, renameT, varToken, tokens_swap]
  · simp [rename, renameT, varToken]

/-- The universal half of an entry set aside, after the token `and`. -/
def univP (e : List Cell) : List Token :=
  if e.head?.isSome then Token.and :: renameT ((fstE e).take 1)
    (Token.or :: Token.neg :: (sndE e ++ freshT ((fstE e).take 1) ((fstE e).drop 1)))
  else []

/-- The existential half of an entry set aside. -/
def exP (e : List Cell) : List Token :=
  renameT ((fstE e).take 1)
    (Token.or :: Token.neg :: (freshT ((fstE e).take 1) ((fstE e).drop 1) ++ sndE e))

/-- The existential conjunct of an entry set aside, after the token `and`. -/
def conjP (e : List Cell) : List Token :=
  if e.head?.isSome then [Token.and, Token.all, Token.x, Token.ex, Token.y, Token.and, Token.neg,
    Token.eq, Token.x, Token.y, Token.or] ++ (exP e).map diagT ++ exP e
  else []

/-- The tokens of the output of Step 4 after renaming and regrouping, from the final state of
the stack machine. -/
def outW (s : List (Cell ⊕ Cell)) : List Token :=
  [Token.and, Token.all, Token.x, Token.all, Token.y, Token.and] ++ sndE (topE (lefts s)) ++
    ((rights s).splitOnP isEnd).flatMap univP ++ [Token.verum] ++
    ((rights s).splitOnP isEnd).flatMap conjP ++
    [Token.and, Token.all, Token.x, Token.ex, Token.y, Token.and, Token.neg, Token.eq, Token.x,
      Token.y, Token.verum, Token.verum]

/-- The entry set aside for a pair, without its end marker. -/
def pieceL (t : Var × Formula ℕ ℕ × Formula ℕ ℕ) : List Cell :=
  (varToken t.1 :: tokens t.2.1).map Sum.inl ++ Sum.inr false :: (tokens t.2.2).map Sum.inl

/-- The output written for the final state of the stack machine on a formula. -/
theorem outW_final (τ : Formula ℕ ℕ) :
    outW ((encE (tokens (qA τ)) (tokens (qB τ).1)).map Sum.inl ++
      ((qL τ).flatMap encL).map Sum.inr) = tokens (outN (qB τ)) := by
  have hsplit : ((qL τ).flatMap encL).splitOnP isEnd = (qL τ).map pieceL ++ [[]] := by
    have : (qL τ).flatMap encL = (qL τ).flatMap (fun t => pieceL t ++ [Sum.inr true]) := by
      refine congrArg (fun F => (qL τ).flatMap F) (funext fun t => ?_)
      simp [encL, encE, pieceL]
    rw [this]
    refine split_sep isEnd (Sum.inr true) rfl pieceL _ fun t _ x hx => ?_
    simp only [pieceL, List.mem_append, List.mem_cons] at hx
    rcases hx with hx | rfl | hx
    · exact isEnd_map _ x hx
    · rfl
    · exact isEnd_map _ x hx
  have hhead : ∀ t, (pieceL t).head?.isSome = true := fun t => by simp [pieceL]
  have hfst : ∀ t, fstE (pieceL t) = varToken t.1 :: tokens t.2.1 := fun t =>
    fstE_encE (varToken t.1 :: tokens t.2.1) (tokens t.2.2)
  have hsnd : ∀ t, sndE (pieceL t) = tokens t.2.2 := fun t =>
    sndE_encE (varToken t.1 :: tokens t.2.1) (tokens t.2.2)
  have hqf := (qf_qB τ).2
  have hu : ∀ t ∈ qL τ, univP (pieceL t) =
      Token.and :: tokens (univN (t.1, t.2.2, frN t.1 t.2.1)) := by
    intro t _
    simp [univP, hhead, hfst, hsnd, univN, tokens_rename, Formula.imp, tokens, tokens_frN]
  have hc : ∀ t ∈ qL τ, conjP (pieceL t) =
      Token.and :: tokens (conjN (distinct (exN (t.1, t.2.2, frN t.1 t.2.1)))) := by
    intro t ht
    have hq : (exN (t.1, t.2.2, frN t.1 t.2.1)).QuantifierFree :=
      qf_rename _ _ ⟨trivial, hqf t ht⟩
    have he : exP (pieceL t) = tokens (exN (t.1, t.2.2, frN t.1 t.2.1)) := by
      simp [exP, hfst, hsnd, exN, tokens_rename, Formula.imp, tokens, tokens_frN]
    simp only [conjP, hhead, if_true, he, conjN, distinct, tokens, tokens_diag _ hq,
      Formula.eq, atomTokens, Term.x, Term.y, termTokens, varToken]
    simp
  have hu' : ((qL τ).map pieceL).flatMap univP =
      ((qB τ).2.map univN).flatMap (fun σ => Token.and :: tokens σ) := by
    rw [qB_snd, List.flatMap_map, List.map_map, List.flatMap_map]
    exact List.flatMap_congr fun t ht => hu t ht
  have hc' : ((qL τ).map pieceL).flatMap conjP =
      ((qB τ).2.map (fun p => conjN (distinct (exN p)))).flatMap
        (fun σ => Token.and :: tokens σ) := by
    rw [qB_snd, List.flatMap_map, List.map_map, List.flatMap_map]
    exact List.flatMap_congr fun t ht => hc t ht
  have h0 := topE_encE (tokens (qA τ)) (tokens (qB τ).1) []
  rw [List.append_nil] at h0
  have hu0 : univP [] = [] := by simp [univP]
  have hc0 : conjP [] = [] := by simp [conjP]
  simp only [outW, lefts_append, lefts_map_inl, lefts_map_inr, rights_append, rights_map_inl,
    rights_map_inr, List.append_nil, List.nil_append, h0, sndE_encE, hsplit,
    List.flatMap_append, List.flatMap_cons, List.flatMap_nil, hu0, hc0, hu', hc']
  simp only [outN, tokens, tokens_bigAnd,
    List.flatMap_append, List.flatMap_cons, List.flatMap_nil, conjN, Formula.eq, atomTokens,
    termTokens, Term.x, Term.y, varToken]
  simp

/-! ### Step 4 on tokens: the procedure is in polynomial time -/

/-- The first part of an entry is computable in polynomial time. -/
theorem pt_fstE : PolyTime fstE :=
  polyTime_comp (g := lefts) (polyTime_beforeSep isMid) polyTime_lefts

/-- The second part of an entry is computable in polynomial time. -/
theorem pt_sndE : PolyTime sndE :=
  polyTime_comp (g := lefts) (polyTime_afterSep isMid) polyTime_lefts

section
variable {Ω : Type} [Fintype Ω]

omit [Fintype Ω] in
/-- Writing an entry is computable in polynomial time. -/
theorem pt_encE {A B : List Ω → List Token} (hA : PolyTime A) (hB : PolyTime B) :
    PolyTime (fun w => encE (A w) (B w)) :=
  polyTime_of_eq (polyTime_append (polyTime_comp hA (polyTime_map (Sum.inl : Token → Cell)))
    (polyTime_cons _ (polyTime_append_const (polyTime_comp hB
      (polyTime_map (Sum.inl : Token → Cell))) _))) fun _ => rfl

omit [Fintype Ω] in
/-- The first part of the top entry is computable in polynomial time. -/
theorem pt_fstTop {st : List Ω → List Cell} (h : PolyTime st) :
    PolyTime (fun w => fstE (topE (st w))) :=
  polyTime_comp (g := fstE) (polyTime_comp (g := topE) h (polyTime_beforeSep isEnd)) pt_fstE

omit [Fintype Ω] in
/-- The second part of the top entry is computable in polynomial time. -/
theorem pt_sndTop {st : List Ω → List Cell} (h : PolyTime st) :
    PolyTime (fun w => sndE (topE (st w))) :=
  polyTime_comp (g := sndE) (polyTime_comp (g := topE) h (polyTime_beforeSep isEnd)) pt_sndE

omit [Fintype Ω] in
/-- The rest of the stack is computable in polynomial time. -/
theorem pt_restE {st : List Ω → List Cell} (h : PolyTime st) :
    PolyTime (fun w => restE (st w)) :=
  polyTime_comp (g := restE) h (polyTime_afterSep isEnd)

omit [Fintype Ω] in
/-- The tokens of a fresh atom are computable in polynomial time. -/
theorem pt_freshT {V A : List Ω → List Token} (hV : PolyTime V) (hA : PolyTime A) :
    PolyTime (fun w => freshT (V w) (A w)) :=
  polyTime_of_eq (polyTime_append_const (polyTime_append (polyTime_append_const
    (polyTime_const_append _ (polyTime_comp (polyTime_comp (polyTime_append
      (polyTime_cons Token.ex hV) hA) (polyTime_flatMap Token.bits))
        (polyTime_map CodeFacts.digit))) _)
    (polyTime_comp hV (polyTime_map swapT))) _) fun _ => rfl

/-- Renaming on tokens is computable in polynomial time. -/
theorem pt_renameT {V W : List Ω → List Token} (hV : PolyTime V) (hW : PolyTime W) :
    PolyTime (fun w => renameT (V w) (W w)) :=
  polyTime_of_eq (pt_if (fun w => decide (V w = [Token.x]))
    (polyTime_decide_eq hV (polyTime_const _)) (polyTime_comp hW (polyTime_map swapT)) hW)
    fun w => by by_cases h : V w = [Token.x] <;> simp [renameT, h]

/-- Every operation on the stack is computable in polynomial time. -/
theorem pt_stkOp (i : QOp) {L : List Ω → List Token} {st : List Ω → List Cell}
    (hL : PolyTime L) (hst : PolyTime st) : PolyTime (fun w => stkOp i (L w) (st w)) := by
  have h1 := pt_fstTop hst
  have h2 := pt_sndTop hst
  have h3 := pt_fstTop (pt_restE hst)
  have h4 := pt_sndTop (pt_restE hst)
  have h5 := pt_restE (pt_restE hst)
  cases i with
  | push => exact polyTime_append (pt_encE hL hL) hst
  | rel =>
      exact polyTime_append (pt_encE hL (polyTime_cons _ (polyTime_cons _
        (polyTime_comp hL polyTime_tail)))) hst
  | var => exact polyTime_append (pt_encE hL (polyTime_const [])) hst
  | neg =>
      exact polyTime_append (pt_encE (polyTime_cons _ h1) (polyTime_cons _ h2)) (pt_restE hst)
  | and =>
      exact polyTime_append (pt_encE (polyTime_cons _ (polyTime_append h1 h3))
        (polyTime_cons _ (polyTime_append h2 h4))) h5
  | or =>
      exact polyTime_append (pt_encE (polyTime_cons _ (polyTime_append h1 h3))
        (polyTime_cons _ (polyTime_append h2 h4))) h5
  | ex =>
      exact polyTime_append (pt_encE (polyTime_cons _ (polyTime_append h1 h3))
        (pt_freshT h1 h3)) h5
  | all =>
      exact polyTime_append (pt_encE (polyTime_cons _ (polyTime_cons _ (polyTime_append h1
        (polyTime_cons _ h3)))) (polyTime_cons _ (pt_freshT h1 (polyTime_cons _ h3)))) h5
  | skip => exact hst

/-- Every entry set aside is computable in polynomial time. -/
theorem pt_addOp (i : QOp) {st : List Ω → List Cell} (hst : PolyTime st) :
    PolyTime (fun w => addOp i (st w)) := by
  have h1 := pt_fstTop hst
  have h3 := pt_fstTop (pt_restE hst)
  have h4 := pt_sndTop (pt_restE hst)
  cases i with
  | ex => exact pt_encE (polyTime_append h1 h3) h4
  | all => exact pt_encE (polyTime_append h1 (polyTime_cons _ h3)) (polyTime_cons _ h4)
  | _ => exact polyTime_const []

end

/-- One step of the stack machine is computable in polynomial time. -/
theorem pt_qStep : PolyTime (fun z : List (Sym ⊕ (Cell ⊕ Cell)) => qStep (lefts z) (rights z)) := by
  have hu : PolyTime (fun z : List (Sym ⊕ (Cell ⊕ Cell)) => (lefts z).reverse) :=
    polyTime_comp polyTime_lefts polyTime_reverse
  have hL : PolyTime (fun z : List (Sym ⊕ (Cell ⊕ Cell)) => lefts (lefts z).reverse) :=
    polyTime_comp hu polyTime_lefts
  have hst : PolyTime (fun z : List (Sym ⊕ (Cell ⊕ Cell)) => lefts (rights z)) :=
    polyTime_comp polyTime_rights polyTime_lefts
  have hLL : PolyTime (fun z : List (Sym ⊕ (Cell ⊕ Cell)) => rights (rights z)) :=
    polyTime_comp polyTime_rights polyTime_rights
  have hsel : ∀ i, PolyTime (fun z : List (Sym ⊕ (Cell ⊕ Cell)) =>
      [decide (qop (lefts z).reverse.head? = i)]) := fun i =>
    polyTime_comp hu (polyTime_ofHead (fun o => [decide (qop o = i)]))
  have hf : ∀ i, PolyTime (fun z : List (Sym ⊕ (Cell ⊕ Cell)) =>
      (stkOp i (lefts (lefts z).reverse) (lefts (rights z))).map Sum.inl ++
        (rights (rights z) ++ addOp i (lefts (rights z))).map Sum.inr) :=
    fun i => polyTime_tagged (pt_stkOp i hL hst) (polyTime_append hLL (pt_addOp i hst))
  exact polyTime_of_eq (polyTime_cases (fun z => qop (lefts z).reverse.head?) hsel
    (fun i z => (stkOp i (lefts (lefts z).reverse) (lefts (rights z))).map Sum.inl ++
      (rights (rights z) ++ addOp i (lefts (rights z))).map Sum.inr) hf) fun z => rfl

/-- The universal half of an entry is computable in polynomial time. -/
theorem pt_univP : PolyTime univP := by
  have hV : PolyTime (fun e : List Cell => (fstE e).take 1) :=
    polyTime_comp pt_fstE (polyTime_take 1)
  have hA : PolyTime (fun e : List Cell => (fstE e).drop 1) :=
    polyTime_comp pt_fstE (polyTime_drop 1)
  exact pt_if _ (pt_head (fun o => o.isSome) polyTime_id) (polyTime_cons _ (pt_renameT hV
    (polyTime_cons _ (polyTime_cons _ (polyTime_append pt_sndE (pt_freshT hV hA))))))
    (polyTime_const [])

/-- The existential conjunct of an entry is computable in polynomial time. -/
theorem pt_conjP : PolyTime conjP := by
  have hV : PolyTime (fun e : List Cell => (fstE e).take 1) :=
    polyTime_comp pt_fstE (polyTime_take 1)
  have hA : PolyTime (fun e : List Cell => (fstE e).drop 1) :=
    polyTime_comp pt_fstE (polyTime_drop 1)
  have hE : PolyTime exP := pt_renameT hV (polyTime_cons _ (polyTime_cons _
    (polyTime_append (pt_freshT hV hA) pt_sndE)))
  exact pt_if _ (pt_head (fun o => o.isSome) polyTime_id) (polyTime_append
    (polyTime_const_append _ (polyTime_comp hE (polyTime_map diagT))) hE) (polyTime_const [])

/-- Writing the output from the final state is computable in polynomial time. -/
theorem pt_outW : PolyTime outW := by
  have hs : PolyTime (fun s : List (Cell ⊕ Cell) => sndE (topE (lefts s))) :=
    pt_sndTop polyTime_lefts
  have hu : PolyTime (fun s : List (Cell ⊕ Cell) => ((rights s).splitOnP isEnd).flatMap univP) :=
    polyTime_comp (g := fun w => (w.splitOnP isEnd).flatMap univP) polyTime_rights
      (pt_split isEnd pt_univP)
  have hc : PolyTime (fun s : List (Cell ⊕ Cell) => ((rights s).splitOnP isEnd).flatMap conjP) :=
    polyTime_comp (g := fun w => (w.splitOnP isEnd).flatMap conjP) polyTime_rights
      (pt_split isEnd pt_conjP)
  exact polyTime_append_const (polyTime_append (polyTime_append_const (polyTime_append
    (polyTime_const_append _ hs) hu) _) hc) _

/-- The budget of the stack machine of Step 4. -/
noncomputable def budQ : Polynomial ℕ := C 20 * X * X + C 15 * X

/-- Step 4 after renaming and regrouping, with the numbering, on tokens. -/
noncomputable def step4W (T : List Token) : List Token :=
  outW (foldP isA qStep (budQ.eval T.length) (lex T).reverse [])

/-- Step 4 on tokens is computable in polynomial time. -/
theorem pt_step4W : PolyTime step4W :=
  polyTime_comp (pt_foldP isA pt_qStep (polyTime_comp pt_lex polyTime_reverse)
    (polyTime_const []) budQ) pt_outW

/-- On the tokens of a formula without counting quantifiers, Step 4 on tokens writes the tokens
of `outN` of `qB`. -/
theorem step4W_tokens (τ : Formula ℕ ℕ) (hτ : τ.CountingFree) :
    step4W (tokens τ) = tokens (outN (qB τ)) := by
  have hM : budQ.eval (tokens τ).length = 20 * (tokens τ).length * (tokens τ).length +
      15 * (tokens τ).length := by simp [budQ]
  obtain ⟨h1, h2⟩ := q_formula τ hτ [] [] (budQ.eval (tokens τ).length) (by simp [hM])
  have h0 : qStep [] [] = [] := by simp [qStep, qop, stkOp, addOp]
  have hw : Within (fun s u => qStep u s) ([] :: (lexemes τ).reverse.map List.reverse) []
      (budQ.eval (tokens τ).length) := by
    rw [← List.singleton_append]
    refine within_append (within_single (by simp) (by rw [h0]; simp)) ?_
    simpa [h0] using h1
  rw [step4W, foldP_eq _ _ _ _ _ (by rw [revLex_split]; exact hw), revLex_split, List.foldl_cons,
    h0]
  have h2' : ((lexemes τ).reverse.map List.reverse).foldl (fun s u => qStep u s) [] =
      (encE (tokens (qA τ)) (tokens (qB τ).1)).map Sum.inl ++
        ((qL τ).flatMap encL).map Sum.inr := by simpa using h2
  rw [h2', outW_final]

/-! ### Step 3 is injective on formulas -/

section
variable {ν κ : Type} [DecidableEq κ]

/-- The atom of the input of Step 3 that an atom over the old names comes from. -/
def unOld : Atom (ν ⊕ κ) κ → Option (Atom ν κ)
  | .eq s t => some (.eq s t)
  | .ord o s t => some (.ord o s t)
  | .rel (.inl P) ts => some (.rel P ts)
  | .rel (.inr _) _ => none

/-- A term with the variable `w` replaced by the constant `c`. -/
def subT (w : Var) (c : κ) : Term κ → Term κ
  | .var v => if v = w then .const c else .var v
  | .const d => .const d

/-- An atom with the variable `w` replaced by the constant `c`. -/
def subA (w : Var) (c : κ) : Atom ν κ → Atom ν κ
  | .eq s t => .eq (subT w c s) (subT w c t)
  | .ord o s t => .ord o (subT w c s) (subT w c t)
  | .rel P ts => .rel P (ts.map (subT w c))

/-- The atom that Step 3 turned into a formula, read back from the formula. -/
def decA : Formula (ν ⊕ κ) κ → Option (Atom ν κ)
  | .atom b => unOld b
  | .ex w (.and (.atom (.rel (.inr c) [.var w'])) ψ) =>
      if w' = w then (decA ψ).map (subA w c) else none
  | _ => none

omit [DecidableEq κ] in
/-- Moving an atom to the old names and back gives the atom. -/
theorem unOld_oldAtom (a : Atom ν κ) :
    unOld (Lax238815.ConstantElimination.oldAtom a) = some a := by
  cases a <;> rfl

omit [DecidableEq κ] in
/-- Replacing a variable in an atom built from a shape acts on its two terms. -/
theorem subA_mk (w : Var) (c : κ) (sh : Shape ν) (s t : Term κ) :
    subA w c (sh.mk s t) = sh.mk (subT w c s) (subT w c t) := by cases sh <;> rfl

/-- The constant elimination of a binary atom is read back as the atom. -/
theorem decA_elim2 (sh : Shape ν) (s t : Term κ) : decA (elim2 sh s t) = some (sh.mk s t) := by
  have hne : ∀ v : Var, oth v ≠ v := oth_ne
  cases s with
  | var a =>
      cases t with
      | var b => simp [elim2, decA, unOld_oldAtom]
      | const c =>
          simp [elim2, decA, mark, Formula.rel, unOld_oldAtom, subA_mk, subT,
            Ne.symm (hne a)]
  | const c =>
      cases t with
      | var b =>
          simp [elim2, decA, mark, Formula.rel, unOld_oldAtom, subA_mk, subT,
            Ne.symm (hne b)]
      | const d =>
          by_cases hcd : c = d
          · subst hcd
            simp [elim2, decA, mark, Formula.rel, unOld_oldAtom, subA_mk, subT]
          · simp [elim2, hcd, decA, mark, Formula.rel, unOld_oldAtom, subA_mk, subT]

/-- The constant elimination of a unary atom is read back as the atom. -/
theorem decA_elim1 (P : ν) (t : Term κ) : decA (elim1 P t) = some (.rel P [t]) := by
  cases t with
  | var a => simp [elim1, decA, unOld_oldAtom]
  | const c => simp [elim1, decA, mark, Formula.rel, unOld_oldAtom, subA, subT]

/-- Step 3 on an atom is read back as the atom. -/
theorem decA_elimAtomFn (a : Atom ν κ) : decA (elimAtomFn a) = some a := by
  cases a with
  | eq s t => exact decA_elim2 .eq s t
  | ord o s t => exact decA_elim2 (.ord o) s t
  | rel P ts =>
      match ts with
      | [] => simp [elimAtomFn, decA, unOld_oldAtom]
      | [t] => exact decA_elim1 P t
      | [s, t] => exact decA_elim2 (.rel P) s t
      | r :: s :: t :: ts => simp [elimAtomFn, decA, unOld_oldAtom]

/-- Step 3 on an atom gives an atom over old names, or a formula `∃w (P_c(w) ∧ χ)`. -/
theorem elimAtomFn_shape (a : Atom ν κ) :
    (∃ b, elimAtomFn a = .atom b ∧ ∀ c ts, b ≠ .rel (.inr c) ts) ∨
      ∃ w c χ, elimAtomFn a = .ex w (.and (.atom (.rel (.inr c) [.var w])) χ) := by
  have hold : ∀ b : Atom ν κ, ∀ c ts, Lax238815.ConstantElimination.oldAtom b ≠
      .rel (.inr c) ts := fun b c ts => by cases b <;> simp [Lax238815.ConstantElimination.oldAtom]
  have h2 : ∀ (sh : Shape ν) (s t : Term κ),
      (∃ b, elim2 sh s t = .atom b ∧ ∀ c ts, b ≠ .rel (.inr c) ts) ∨
        ∃ w c χ, elim2 sh s t = .ex w (.and (.atom (.rel (.inr c) [.var w])) χ) := by
    intro sh s t
    cases s with
    | var a =>
        cases t with
        | var b => exact Or.inl ⟨_, rfl, hold _⟩
        | const c => exact Or.inr ⟨_, c, _, rfl⟩
    | const c =>
        cases t with
        | var b => exact Or.inr ⟨_, c, _, rfl⟩
        | const d =>
            by_cases hcd : c = d
            · exact Or.inr ⟨.x, c, _, by simp only [elim2, hcd, if_true]; rfl⟩
            · exact Or.inr ⟨.x, c, _, by simp only [elim2, hcd, if_false]; rfl⟩
  cases a with
  | eq s t => exact h2 .eq s t
  | ord o s t => exact h2 (.ord o) s t
  | rel P ts =>
      match ts with
      | [] => exact Or.inl ⟨_, rfl, hold _⟩
      | [t] =>
          cases t with
          | var a => exact Or.inl ⟨_, rfl, hold _⟩
          | const c => exact Or.inr ⟨_, c, _, rfl⟩
      | [s, t] => exact h2 (.rel P) s t
      | r :: s :: t :: ts => exact Or.inl ⟨_, rfl, hold _⟩

/-- Step 3 never writes a bare atom `P_c(…)`. -/
theorem mapAtoms_ne_mark (α : Formula ν κ) (c : κ) (ts : List (Term κ)) :
    mapAtoms elimAtomFn α ≠ .atom (.rel (.inr c) ts) := by
  cases α with
  | atom a =>
      rcases elimAtomFn_shape a with ⟨b, hb, hb'⟩ | ⟨w, d, χ, hb⟩
      · simp only [mapAtoms, hb, ne_eq, Formula.atom.injEq]
        exact hb' c ts
      · simp [mapAtoms, hb]
  | _ => simp [mapAtoms]

/-- Step 3 is injective on formulas. -/
theorem elimF_inj : ∀ φ φ' : Formula ν κ, elimF φ = elimF φ' → φ = φ' := by
  intro φ
  induction φ with
  | atom a =>
      intro φ' e
      cases φ' with
      | atom a' =>
          have := congrArg decA e
          simp only [elimF, mapAtoms, decA_elimAtomFn, Option.some.injEq] at this
          rw [this]
      | ex v ψ' =>
          exfalso
          rcases elimAtomFn_shape a with ⟨b, hb, _⟩ | ⟨w, c, χ, hb⟩
          · simp [elimF, mapAtoms, hb] at e
          · simp only [elimF, mapAtoms, hb, Formula.ex.injEq] at e
            cases ψ' with
            | and α β =>
                simp only [mapAtoms, Formula.and.injEq] at e
                exact mapAtoms_ne_mark α c _ e.2.1.symm
            | atom b =>
                rcases elimAtomFn_shape b with ⟨b', hb', _⟩ | ⟨w', c', χ', hb'⟩
                · simp [mapAtoms, hb'] at e
                · simp [mapAtoms, hb'] at e
            | _ => simp [mapAtoms] at e
      | _ =>
          exfalso
          rcases elimAtomFn_shape a with ⟨b, hb, _⟩ | ⟨w, c, χ, hb⟩ <;>
            simp [elimF, mapAtoms, hb] at e
  | ex v ψ ih =>
      intro φ' e
      cases φ' with
      | ex v' ψ' =>
          simp only [elimF, mapAtoms, Formula.ex.injEq] at e
          rw [e.1, ih ψ' e.2]
      | atom a =>
          exfalso
          rcases elimAtomFn_shape a with ⟨b, hb, _⟩ | ⟨w, c, χ, hb⟩
          · simp [elimF, mapAtoms, hb] at e
          · simp only [elimF, mapAtoms, hb, Formula.ex.injEq] at e
            cases ψ with
            | and α β =>
                simp only [mapAtoms, Formula.and.injEq] at e
                exact mapAtoms_ne_mark α c _ e.2.1
            | atom b =>
                rcases elimAtomFn_shape b with ⟨b', hb', _⟩ | ⟨w', c', χ', hb'⟩
                · simp [mapAtoms, hb'] at e
                · simp [mapAtoms, hb'] at e
            | _ => simp [mapAtoms] at e
      | _ => simp [elimF, mapAtoms] at e
  | verum =>
      intro φ' e
      cases φ' with
      | atom a =>
          rcases elimAtomFn_shape a with ⟨b, hb, _⟩ | ⟨w, c, χ, hb⟩ <;>
            simp [elimF, mapAtoms, hb] at e
      | _ => simp_all [elimF, mapAtoms]
  | neg ψ ih =>
      intro φ' e
      cases φ' with
      | neg ψ' => simp only [elimF, mapAtoms, Formula.neg.injEq] at e; rw [ih ψ' e]
      | atom a =>
          rcases elimAtomFn_shape a with ⟨b, hb, _⟩ | ⟨w, c, χ, hb⟩ <;>
            simp [elimF, mapAtoms, hb] at e
      | _ => simp [elimF, mapAtoms] at e
  | and ψ χ ih₁ ih₂ =>
      intro φ' e
      cases φ' with
      | and ψ' χ' =>
          simp only [elimF, mapAtoms, Formula.and.injEq] at e
          rw [ih₁ ψ' e.1, ih₂ χ' e.2]
      | atom a =>
          rcases elimAtomFn_shape a with ⟨b, hb, _⟩ | ⟨w, c, χ, hb⟩ <;>
            simp [elimF, mapAtoms, hb] at e
      | _ => simp [elimF, mapAtoms] at e
  | or ψ χ ih₁ ih₂ =>
      intro φ' e
      cases φ' with
      | or ψ' χ' =>
          simp only [elimF, mapAtoms, Formula.or.injEq] at e
          rw [ih₁ ψ' e.1, ih₂ χ' e.2]
      | atom a =>
          rcases elimAtomFn_shape a with ⟨b, hb, _⟩ | ⟨w, c, χ, hb⟩ <;>
            simp [elimF, mapAtoms, hb] at e
      | _ => simp [elimF, mapAtoms] at e
  | all v ψ ih =>
      intro φ' e
      cases φ' with
      | all v' ψ' =>
          simp only [elimF, mapAtoms, Formula.all.injEq] at e
          rw [e.1, ih ψ' e.2]
      | atom a =>
          rcases elimAtomFn_shape a with ⟨b, hb, _⟩ | ⟨w, c, χ, hb⟩ <;>
            simp [elimF, mapAtoms, hb] at e
      | _ => simp [elimF, mapAtoms] at e
  | exGe n v ψ ih =>
      intro φ' e
      cases φ' with
      | exGe n' v' ψ' =>
          simp only [elimF, mapAtoms, Formula.exGe.injEq] at e
          rw [e.1, e.2.1, ih ψ' e.2.2]
      | atom a =>
          rcases elimAtomFn_shape a with ⟨b, hb, _⟩ | ⟨w, c, χ, hb⟩ <;>
            simp [elimF, mapAtoms, hb] at e
      | _ => simp [elimF, mapAtoms] at e

end

/-- Numbering the names by an injective `f` is injective on formulas. -/
theorem number_inj {μ : Type} (f : μ → ℕ) (hf : Function.Injective f) :
    ∀ φ φ' : Formula μ ℕ, number f id φ = number f id φ' → φ = φ' := by
  have hts : ∀ ts : List (Term ℕ), ts.map (numberTerm id) = ts := fun ts => by
    conv_rhs => rw [← List.map_id ts]
    exact List.map_congr_left fun t _ => numberTerm_id t
  intro φ
  induction φ with
  | atom a =>
      intro φ' e
      cases φ' with
      | atom b =>
          simp only [number, Formula.atom.injEq] at e
          congr 1
          cases a <;> cases b <;> simp_all [numberAtom, numberTerm_id, hf.eq_iff]
      | _ => simp [number] at e
  | verum => intro φ' e; cases φ' <;> simp_all [number]
  | neg ψ ih =>
      intro φ' e
      cases φ' with
      | neg ψ' => simp only [number, Formula.neg.injEq] at e; rw [ih ψ' e]
      | _ => simp [number] at e
  | and ψ χ ih₁ ih₂ =>
      intro φ' e
      cases φ' with
      | and ψ' χ' => simp only [number, Formula.and.injEq] at e; rw [ih₁ ψ' e.1, ih₂ χ' e.2]
      | _ => simp [number] at e
  | or ψ χ ih₁ ih₂ =>
      intro φ' e
      cases φ' with
      | or ψ' χ' => simp only [number, Formula.or.injEq] at e; rw [ih₁ ψ' e.1, ih₂ χ' e.2]
      | _ => simp [number] at e
  | ex v ψ ih =>
      intro φ' e
      cases φ' with
      | ex v' ψ' => simp only [number, Formula.ex.injEq] at e; rw [e.1, ih ψ' e.2]
      | _ => simp [number] at e
  | all v ψ ih =>
      intro φ' e
      cases φ' with
      | all v' ψ' => simp only [number, Formula.all.injEq] at e; rw [e.1, ih ψ' e.2]
      | _ => simp [number] at e
  | exGe n v ψ ih =>
      intro φ' e
      cases φ' with
      | exGe n' v' ψ' =>
          simp only [number, Formula.exGe.injEq] at e; rw [e.1, e.2.1, ih ψ' e.2.2]
      | _ => simp [number] at e

/-! ### Steps 2 and 3 without repeated conjuncts -/

/-- The list `A` followed by the members of `L` not met before, each once. -/
def ddL {α : Type} [DecidableEq α] : List α → List α → List α
  | A, [] => A
  | A, u :: L => ddL (if u ∈ A then A else A ++ [u]) L

/-- Adding members not met before keeps a list without repetitions. -/
theorem ddL_nodup {α : Type} [DecidableEq α] :
    ∀ (A L : List α), A.Nodup → (ddL A L).Nodup
  | _, [], h => h
  | A, u :: L, h => by
      rw [ddL]
      refine ddL_nodup _ L ?_
      split_ifs with hu
      · exact h
      · exact h.append (List.nodup_singleton u) (by simpa using hu)

/-- The members of `ddL A L` are those of `A` and of `L`. -/
theorem mem_ddL {α : Type} [DecidableEq α] :
    ∀ (A L : List α) (x : α), x ∈ ddL A L ↔ x ∈ A ∨ x ∈ L
  | A, [], x => by simp [ddL]
  | A, u :: L, x => by
      rw [ddL, mem_ddL]
      split_ifs with hu
      · constructor
        · rintro (h | h)
          · exact Or.inl h
          · exact Or.inr (List.mem_cons_of_mem _ h)
        · rintro (h | h)
          · exact Or.inl h
          · rcases List.mem_cons.1 h with rfl | h
            · exact Or.inl hu
            · exact Or.inr h
      · simp only [List.mem_append, List.mem_cons]
        tauto

/-- Removing repetitions commutes with an injective map. -/
theorem ddL_map {α β : Type} [DecidableEq α] [DecidableEq β] (f : α → β)
    (hf : Function.Injective f) :
    ∀ (A L : List α), ddL (A.map f) (L.map f) = (ddL A L).map f
  | A, [] => rfl
  | A, u :: L => by
      rw [List.map_cons, ddL, ddL]
      have hm : f u ∈ A.map f ↔ u ∈ A := List.mem_map_of_injective hf
      by_cases hu : u ∈ A
      · rw [if_pos (hm.2 hu), if_pos hu, ddL_map f hf A L]
      · rw [if_neg (fun h => hu (hm.1 h)), if_neg hu, ← ddL_map f hf (A ++ [u]) L]
        simp

/-- Removing repetitions from a list commutes with an injective map. -/
theorem ddL_nil_map {α β : Type} [DecidableEq α] [DecidableEq β] (f : α → β)
    (hf : Function.Injective f) (L : List α) : ddL [] (L.map f) = (ddL [] L).map f :=
  ddL_map f hf [] L

/-- Words written one after another, each followed by a separator. -/
def encD (A : List (List Token)) : List (Token ⊕ Unit) :=
  A.flatMap (fun w => w.map Sum.inl ++ [Sum.inr ()])

/-- The pieces of `s` equal to `u`. -/
def hitsD (u s : List (Token ⊕ Unit)) : List Unit :=
  (s.splitOnP Sum.isRight).flatMap (fun e => if decide (e = u) then [()] else [])

/-- One step of the removal of repeated pieces: a new non-empty piece is added. -/
def ddU (u s : List (Token ⊕ Unit)) : List (Token ⊕ Unit) :=
  if u.head?.isSome then (if (hitsD u s).head?.isSome then s else s ++ (u ++ [Sum.inr ()]))
  else s

/-- The written words, the separators read as `and`, each word after an `and`. -/
def outD (s : List (Token ⊕ Unit)) : List Token :=
  ((Token.and :: s.map (Sum.elim id (fun _ => Token.and))).reverse.tail).reverse

/-- There is a piece of `s` equal to `u` iff `u` is a piece of `s`. -/
theorem hitsD_iff (u s : List (Token ⊕ Unit)) :
    (hitsD u s).head?.isSome = true ↔ u ∈ s.splitOnP Sum.isRight := by
  unfold hitsD
  constructor
  · intro h
    by_contra hu
    have : (s.splitOnP Sum.isRight).flatMap
        (fun e => if decide (e = u) then [()] else []) = [] := by
      rw [List.flatMap_eq_nil_iff]
      intro e he
      have : e ≠ u := fun h' => hu (h' ▸ he)
      simp [this]
    rw [this] at h
    simp at h
  · intro h
    obtain ⟨l₁, l₂, e⟩ := List.append_of_mem h
    rw [e]
    simp

/-- The pieces of written words are the words, then the empty piece. -/
theorem encD_split (A : List (List Token)) :
    (encD A).splitOnP Sum.isRight = A.map (List.map Sum.inl) ++ [[]] :=
  split_sep _ (Sum.inr ()) rfl (List.map Sum.inl) A fun w _ x hx => by
    obtain ⟨t, _, rfl⟩ := List.mem_map.1 hx
    rfl

/-- On written words, a step adds a non-empty word iff it is new. -/
theorem ddU_encD (A : List (List Token)) (w : List Token) (hw : w ≠ []) :
    ddU (w.map Sum.inl) (encD A) = encD (if w ∈ A then A else A ++ [w]) := by
  have h1 : (w.map Sum.inl : List (Token ⊕ Unit)).head?.isSome = true := by
    cases w with
    | nil => exact absurd rfl hw
    | cons t w => rfl
  have h2 : (hitsD (w.map Sum.inl) (encD A)).head?.isSome = true ↔ w ∈ A := by
    rw [hitsD_iff, encD_split, List.mem_append, List.mem_singleton,
      List.mem_map_of_injective (List.map_injective_iff.2 Sum.inl_injective)]
    constructor
    · rintro (h | h)
      · exact h
      · exact absurd (List.map_eq_nil_iff.1 h) hw
    · exact Or.inl
  rw [ddU, if_pos h1]
  by_cases hA : w ∈ A
  · rw [if_pos (h2.2 hA), if_pos hA]
  · rw [if_neg (fun h => hA (h2.1 h)), if_neg hA]
    simp [encD]

/-- The written words of `ddL A L` are at most as long as those of `A` and `L`. -/
theorem length_encD_ddL : ∀ (A L : List (List Token)),
    (encD (ddL A L)).length ≤ (encD A).length + (encD L).length
  | A, [] => by simp [ddL, encD]
  | A, u :: L => by
      rw [ddL]
      refine (length_encD_ddL _ L).trans ?_
      split_ifs <;> simp [encD] <;> omega

/-- With a large budget, the fold over the pieces of written words removes repetitions. -/
theorem fold_ddU (m : ℕ) : ∀ (L A : List (List Token)), (∀ w ∈ L, w ≠ []) →
    (encD A).length + (encD L).length ≤ m →
    (L.map (List.map Sum.inl)).foldl (fun s u => (ddU u s).take m) (encD A) =
      encD (ddL A L)
  | [], A, _, _ => rfl
  | w :: L, A, hL, hm => by
      have hw := hL w (by simp)
      have hL' : ∀ v ∈ L, v ≠ [] := fun v hv => hL v (by simp [hv])
      have hlen : (encD (w :: L)).length = w.length + 1 + (encD L).length := by
        simp [encD]; omega
      rw [List.map_cons, List.foldl_cons, ddU_encD A w hw, ddL]
      by_cases hA : w ∈ A
      · simp only [hA, if_true]
        rw [List.take_of_length_le (by omega)]
        exact fold_ddU m L A hL' (by omega)
      · simp only [hA, if_false]
        have : (encD (A ++ [w])).length = (encD A).length + w.length + 1 := by
          simp [encD]; omega
        rw [List.take_of_length_le (by omega)]
        exact fold_ddU m L _ hL' (by omega)

/-- With a large budget, the fold of `ddU` writes the words without repetitions. -/
theorem foldP_ddU (m : ℕ) (L : List (List Token)) (hL : ∀ w ∈ L, w ≠ [])
    (hm : (encD L).length ≤ m) :
    foldP Sum.isRight ddU m (encD L) [] = encD (ddL [] L) := by
  have h0 : (encD []).length + (encD L).length ≤ m := by simpa [encD] using hm
  have h := fold_ddU m L [] hL h0
  have hlen := length_encD_ddL [] L
  rw [foldP, encD_split, List.foldl_append, show (encD [] : List (Token ⊕ Unit)) = [] from rfl] at *
  rw [h]
  simp only [List.foldl_cons, List.foldl_nil, ddU, List.head?_nil, Option.isSome_none,
    Bool.false_eq_true, if_false]
  exact List.take_of_length_le (by simp only [List.length_nil] at hlen; omega)

/-- Reading written words with `and` before each word. -/
theorem outD_encD (A : List (List Token)) :
    outD (encD A) = A.flatMap (fun w => Token.and :: w) := by
  have key : ∀ A : List (List Token), Token.and :: (encD A).map
      (Sum.elim id (fun _ => Token.and)) = A.flatMap (fun w => Token.and :: w) ++ [Token.and] := by
    intro A
    induction A with
    | nil => rfl
    | cons w A ih =>
        have e : encD (w :: A) = w.map Sum.inl ++ [Sum.inr ()] ++ encD A := by simp [encD]
        rw [e, List.map_append, List.map_append, List.map_map]
        simp only [List.map_cons, List.map_nil, Sum.elim_inr, List.flatMap_cons]
        rw [show (Sum.elim id (fun _ => Token.and) ∘ Sum.inl : Token → Token) = id from rfl,
          List.map_id]
        rw [List.cons_append, List.append_assoc, List.singleton_append, ih]
        simp
  rw [outD, key]
  simp

/-- The test whether a piece is new, and the step, are computable in polynomial time. -/
theorem pt_ddU : PolyTime (fun z : List ((Token ⊕ Unit) ⊕ (Token ⊕ Unit)) =>
    ddU (lefts z) (rights z)) := by
  have hK : PolyTime (fun z : List ((Token ⊕ Unit) ⊕ (Token ⊕ Unit)) =>
      if decide (lefts z = rights z) then [()] else []) :=
    pt_if _ (polyTime_decide_eq polyTime_lefts polyTime_rights) (polyTime_const [()])
      (polyTime_const [])
  have hh : PolyTime (fun z : List ((Token ⊕ Unit) ⊕ (Token ⊕ Unit)) =>
      hitsD (lefts z) (rights z)) :=
    pt_piecesK Sum.isRight (K := fun e u => if decide (e = u) then [()] else []) hK
      polyTime_rights polyTime_lefts
  exact pt_if _ (pt_head _ polyTime_lefts)
    (pt_if _ (pt_head (fun o => o.isSome) hh) polyTime_rights
      (polyTime_append polyTime_rights (polyTime_append_const polyTime_lefts _)))
    polyTime_rights

/-- Reading written words is computable in polynomial time. -/
theorem pt_outD : PolyTime outD :=
  polyTime_comp (polyTime_comp (polyTime_comp (polyTime_cons _ (polyTime_map _))
    polyTime_reverse) polyTime_tail) polyTime_reverse

/-- The tokens of a numbered conjunct of Step 2 after Step 3. -/
def tk2 (σ : Formula (ℕ ⊕ Atom ℕ ℕ) ℕ) : List Token := tokens (number fnum id (elimF σ))

/-- Distinct conjuncts of Step 2 have distinct tokens after Step 3. -/
theorem tk2_injective : Function.Injective tk2 := fun σ σ' h =>
  elimF_inj σ σ' (number_inj fnum fnum_injective _ _ (CodeFacts.tokens_injective h))

/-- Distinct added conjuncts have distinct tokens. -/
theorem tkA_injective :
    Function.Injective (fun σ : Formula ((ℕ ⊕ Atom ℕ ℕ) ⊕ ℕ) ℕ => tokens (number fnum id σ)) :=
  fun _ _ h => number_inj fnum fnum_injective _ _ (CodeFacts.tokens_injective h)

/-- The written conjuncts of Step 2 after Step 3, from the tokens. -/
def wl2 (T : List Token) : List (Token ⊕ Unit) :=
  ([Token.all, Token.x, Token.all, Token.y] ++ mainW T).map Sum.inl ++ [Sum.inr ()] ++
    heartsWith (fun w => w.map Sum.inl ++ [Sum.inr ()]) T

/-- The written added conjuncts, from the tokens. -/
def wad (T : List Token) : List (Token ⊕ Unit) :=
  addedWith (fun w => w.map Sum.inl ++ [Sum.inr ()]) T

/-- On the tokens of a formula, `wl2` writes the conjuncts of Step 2 after Step 3. -/
theorem wl2_tokens (ψ : Formula ℕ ℕ) : wl2 (tokens ψ) = encD ((l2 ψ).map tk2) := by
  rw [wl2, heartsWith_tokens, mainW_tokens, encD, l2, List.map_cons, List.flatMap_cons,
    List.flatMap_map]
  simp [tk2, elimF, mapAtoms, number, tokens, varToken]

/-- On the tokens of a formula, `wad` writes the conjuncts added by Step 3. -/
theorem wad_tokens (ψ : Formula ℕ ℕ) :
    wad (tokens ψ) = encD ((addedList (μ := ℕ ⊕ Atom ℕ ℕ) (constList ψ)).map
      (fun σ => tokens (number fnum id σ))) := by
  rw [wad, addedWith_tokens, encD, List.flatMap_map]

/-- The function `wl2` is computable in polynomial time. -/
theorem pt_wl2 : PolyTime wl2 :=
  polyTime_append (polyTime_append_const (polyTime_comp (polyTime_const_append _ pt_mainW)
    (polyTime_map _)) _) (pt_heartsWith (polyTime_append_const (polyTime_map _) _))

/-- The function `wad` is computable in polynomial time. -/
theorem pt_wad : PolyTime wad := pt_addedWith (polyTime_append_const (polyTime_map _) _)

open Classical in
/-- The output of Step 2 without repeated conjuncts. -/
noncomputable def phi2D (ψ : Formula ℕ ℕ) : Formula (ℕ ⊕ Atom ℕ ℕ) ℕ :=
  Formula.bigAnd (ddL [] (l2 ψ))

open Classical in
/-- The output of Step 3 without repeated conjuncts. -/
noncomputable def phi3D (ψ : Formula ℕ ℕ) : Formula ((ℕ ⊕ Atom ℕ ℕ) ⊕ ℕ) ℕ :=
  Formula.bigAnd (elimF (phi2D ψ) :: ddL [] (addedList (constList ψ)))

/-- Steps 2 and 3 and the numbering, without repeated conjuncts, on tokens, with budgets `B₁`
and `B₂`. -/
def stepsD (B₁ B₂ : Polynomial ℕ) (T : List Token) : List Token :=
  [Token.and] ++ outD (foldP Sum.isRight ddU (B₁.eval T.length) (wl2 T) []) ++
    [Token.verum] ++ outD (foldP Sum.isRight ddU (B₂.eval T.length) (wad T) []) ++
    [Token.verum]

/-- Steps 2 and 3 without repeated conjuncts are computable in polynomial time. -/
theorem pt_stepsD (B₁ B₂ : Polynomial ℕ) : PolyTime (stepsD B₁ B₂) :=
  polyTime_append_const (polyTime_append (polyTime_append_const (polyTime_const_append _
    (polyTime_comp (pt_foldP Sum.isRight pt_ddU pt_wl2 (polyTime_const []) B₁) pt_outD)) _)
    (polyTime_comp (pt_foldP Sum.isRight pt_ddU pt_wad (polyTime_const []) B₂) pt_outD)) _

/-- With large budgets, `stepsD` writes the tokens of the numbered `phi3D`. -/
theorem stepsD_tokens (B₁ B₂ : Polynomial ℕ) (h₁ : ∀ T, (wl2 T).length ≤ B₁.eval T.length)
    (h₂ : ∀ T, (wad T).length ≤ B₂.eval T.length) (ψ : Formula ℕ ℕ) :
    stepsD B₁ B₂ (tokens ψ) = tokens (number fnum id (phi3D ψ)) := by
  classical
  have hne : ∀ τ : Formula ℕ ℕ, tokens τ ≠ [] := fun τ h => by
    have := length_tokens_pos τ
    rw [h] at this
    simp at this
  have e₁ := foldP_ddU (B₁.eval (tokens ψ).length) ((l2 ψ).map tk2)
    (fun w hw => by obtain ⟨σ, _, rfl⟩ := List.mem_map.1 hw; exact hne _)
    (by rw [← wl2_tokens]; exact h₁ _)
  have e₂ := foldP_ddU (B₂.eval (tokens ψ).length)
    ((addedList (μ := ℕ ⊕ Atom ℕ ℕ) (constList ψ)).map (fun σ => tokens (number fnum id σ)))
    (fun w hw => by obtain ⟨σ, _, rfl⟩ := List.mem_map.1 hw; exact hne _)
    (by rw [← wad_tokens]; exact h₂ _)
  rw [← wl2_tokens] at e₁
  rw [← wad_tokens] at e₂
  rw [stepsD, e₁, e₂, ddL_nil_map tk2 tk2_injective, ddL_nil_map _ tkA_injective, outD_encD,
    outD_encD]
  rw [phi3D, phi2D, number_bigAnd, List.map_cons, tokens_bigAnd, elimF, mapAtoms_bigAnd,
    number_bigAnd, List.flatMap_cons, tokens_bigAnd]
  simp [tk2, elimF, List.flatMap_map]

/-! ### The outputs of Steps 2 and 3 without repeated conjuncts -/

/-- The members of `l2 φ` are the conjuncts of the output of Step 2. -/
theorem mem_l2 {ν κ : Type} (φ : Formula ν κ) (σ : Formula (ν ⊕ Atom ν κ) κ) :
    σ ∈ l2 φ ↔ σ = Formula.all Var.x (Formula.all Var.y (hat φ)) ∨
      ∃ γ ∈ GammaPlus φ, ∃ ρ, IsSubst φ ρ ∧ σ = heart γ ρ := by
  simp only [l2, heartList, List.mem_cons, List.mem_flatMap, List.mem_map, mem_g1List]
  constructor
  · rintro (h | ⟨γ, hγ, p, hp, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨γ, hγ, _, isSubst_substOf hp, rfl⟩
  · rintro (h | ⟨γ, hγ, ρ, hρ, rfl⟩)
    · exact Or.inl h
    · obtain ⟨hp, he⟩ := substOf_of_isSubst hρ
      exact Or.inr ⟨γ, hγ, _, hp, by rw [he]⟩

/-- `phi2D ψ` is an output of Step 2. -/
theorem arity_phi2D (ψ : Formula ℕ ℕ) : Scott.ArityOutput ψ (phi2D ψ) := by
  classical
  unfold phi2D
  refine ⟨_, ddL_nodup _ _ List.nodup_nil, fun σ => ?_, rfl⟩
  rw [mem_ddL, Set.mem_ofPred_eq, ← mem_l2]
  simp

/-- The members of `phi2D ψ` are the members of `l2 ψ`. -/
theorem mem_phi2D (ψ : Formula ℕ ℕ) (a : Atom (ℕ ⊕ Atom ℕ ℕ) ℕ) :
    a ∈ (phi2D ψ).atoms ↔ a ∈ (Formula.bigAnd (l2 ψ)).atoms := by
  unfold phi2D
  rw [mem_atoms_bigAnd, mem_atoms_bigAnd]
  simp [mem_ddL]

/-- The output `phi2D ψ` of Step 2 has the constants of `ψ`. -/
theorem consts_phi2D (ψ : Formula ℕ ℕ) : (phi2D ψ).consts = ψ.consts := by
  ext c
  constructor
  · rintro ⟨a, ha, hca⟩
    rw [mem_phi2D, mem_atoms_bigAnd] at ha
    obtain ⟨σ, hσ, haσ⟩ := ha
    rcases (mem_l2 ψ σ).1 hσ with rfl | ⟨γ, _, ρ, hρ, rfl⟩
    · obtain ⟨b, hb, hab⟩ := (mem_atoms_hat ψ a).1 haσ
      exact ⟨b, hb, Scott.consts_hatAtom b a hab c hca⟩
    · exact Scott.consts_heart ψ γ ρ hρ a haσ c hca
  · rintro ⟨b, hb, hcb⟩
    rcases Scott.const_in_output ψ b hb c hcb with ⟨a, ha, hca⟩ | ⟨γ, hγ, ρ, hρ, a, ha, hca⟩
    · refine ⟨a, (mem_phi2D ψ a).2 ((mem_atoms_bigAnd _ a).2 ⟨_, (mem_l2 ψ _).2 (Or.inl rfl),
        ha⟩), hca⟩
    · refine ⟨a, (mem_phi2D ψ a).2 ((mem_atoms_bigAnd _ a).2 ⟨_, (mem_l2 ψ _).2
        (Or.inr ⟨γ, hγ, ρ, hρ, rfl⟩), ha⟩), hca⟩

/-- The predicates of `phi2D ψ` have arity `1` or `2`. -/
theorem preds_phi2D (ψ : Formula ℕ ℕ) : ∀ p ∈ (phi2D ψ).preds, p.2 = 1 ∨ p.2 = 2 := by
  rintro p ⟨ts, ha, hlen⟩
  have hnow := Lax238815.ConstantElimination.now_arity ψ
  rw [mem_phi2D, mem_atoms_bigAnd] at ha
  obtain ⟨σ, hσ, haσ⟩ := ha
  rcases (mem_l2 ψ σ).1 hσ with rfl | ⟨γ, _, ρ, _, rfl⟩
  · exact hnow.1 p ⟨ts, haσ, hlen⟩
  · exact hnow.2 γ ρ p ⟨ts, haσ, hlen⟩

/-- The atoms of `phi2D ψ` have at most two terms. -/
theorem terms_phi2D (ψ : Formula ℕ ℕ) : ∀ a ∈ (phi2D ψ).atoms, a.terms.length ≤ 2 := by
  intro a ha
  cases a with
  | eq s t => simp [Atom.terms]
  | ord o s t => simp [Atom.terms]
  | rel P ts =>
      have h12 := preds_phi2D ψ (P, ts.length) ⟨ts, ha, rfl⟩
      simp only [Atom.terms]
      omega

/-- A variable other than `a` is the other variable. -/
theorem eq_oth (a u : Var) (h : u ≠ a) : u = oth a := by
  cases a <;> cases u <;> simp_all [oth]

/-- An atom of a shape whose predicate is a binary predicate of `φ` has its predicate among the
predicates of `φ`, whatever its two terms. -/
theorem preds_mk {ν : Type} (φ : Formula ν ℕ) (sh : Shape ν)
    (hsh : ∀ P, sh = .rel P → (P, 2) ∈ φ.preds) (s t : Term ℕ) :
    ∀ P ts, sh.mk s t = Atom.rel P ts → (P, ts.length) ∈ φ.preds := by
  intro P ts h
  cases sh with
  | eq => simp [Shape.mk] at h
  | ord o => simp [Shape.mk] at h
  | rel Q =>
      simp only [Shape.mk, Atom.rel.injEq] at h
      obtain ⟨h1, h2⟩ := h
      subst h1 h2
      exact hsh _ rfl

/-- Step 3 on a binary atom, each replacement by a variable that the atom lacks, as every
predicate of `φ` has arity `1` or `2`. -/
theorem elimAtom_elim2_of {ν : Type} (φ : Formula ν ℕ) (har : ∀ p ∈ φ.preds, p.2 = 1 ∨ p.2 = 2)
    (sh : Shape ν) (hsh : ∀ P, sh = .rel P → (P, 2) ∈ φ.preds) (s t : Term ℕ) :
    ElimAtom (sh.mk s t) (elim2 sh s t) := by
  have hdone : ∀ a b : Var, ElimAtom (sh.mk (Term.var a : Term ℕ) (.var b))
      (.atom (Lax238815.ConstantElimination.oldAtom (sh.mk (Term.var a : Term ℕ) (.var b)))) :=
    fun a b => ElimAtom.done _ (by rw [consts_mk]; simp [Term.consts])
  have hlack : ∀ (a : Var) (c : ℕ) (s' t' : Term ℕ), c ∈ (sh.mk s' t').consts →
      (sh.mk s' t').vars = {a} → oth a ∉ (sh.mk s' t').vars := by
    intro a c s' t' hc hv
    obtain ⟨u, hu⟩ := Lax238815.ConstantElimination.lacks_variable φ har (sh.mk s' t')
      (preds_mk φ sh hsh s' t') c hc
    have hua : u ≠ a := fun h => hu (by rw [hv, h]; rfl)
    rw [← eq_oth a u hua]
    exact hu
  cases s with
  | var a =>
      cases t with
      | var b => exact hdone a b
      | const c =>
          refine ElimAtom.step _ c (oth a) _ (by rw [consts_mk]; simp [Term.consts])
            (hlack a c _ _ (by rw [consts_mk]; simp [Term.consts])
              (by rw [vars_mk]; simp [Term.vars])) ?_
          rw [replAtom_mk]
          simpa [replTerm] using hdone a (oth a)
  | const c =>
      cases t with
      | var b =>
          refine ElimAtom.step _ c (oth b) _ (by rw [consts_mk]; simp [Term.consts])
            (hlack b c _ _ (by rw [consts_mk]; simp [Term.consts])
              (by rw [vars_mk]; simp [Term.vars])) ?_
          rw [replAtom_mk]
          simpa [replTerm] using hdone (oth b) b
      | const d =>
          by_cases hcd : c = d
          · subst hcd
            simp only [elim2, if_true]
            refine ElimAtom.step _ c .x _ (by rw [consts_mk]; simp [Term.consts])
              (by rw [vars_mk]; simp [Term.vars]) ?_
            rw [replAtom_mk]
            simpa [replTerm] using hdone .x .x
          · simp only [elim2, if_neg hcd]
            refine ElimAtom.step _ c .x _ (by rw [consts_mk]; simp [Term.consts])
              (by rw [vars_mk]; simp [Term.vars]) ?_
            rw [replAtom_mk]
            have hdc : ¬ d = c := fun h => hcd h.symm
            simp only [replTerm, if_true, if_neg hdc]
            refine ElimAtom.step _ d (oth .x) _ (by rw [consts_mk]; simp [Term.consts])
              (hlack .x d _ _ (by rw [consts_mk]; simp [Term.consts])
                (by rw [vars_mk]; simp [Term.vars])) ?_
            rw [replAtom_mk]
            simpa [replTerm, oth] using hdone .x .y

/-- Step 3 on a formula whose atoms are atoms of `phi2D ψ`. -/
theorem elim_of_phi2D (ψ : Formula ℕ ℕ) : ∀ χ : Formula (ℕ ⊕ Atom ℕ ℕ) ℕ,
    (∀ a ∈ χ.atoms, a ∈ (phi2D ψ).atoms) → Elim χ (elimF χ) := by
  have har := preds_phi2D ψ
  intro χ
  induction χ with
  | verum => intro _; exact Elim.verum
  | atom a =>
      intro h
      have ha : a ∈ (phi2D ψ).atoms := h a rfl
      refine Elim.atom _ _ ?_
      cases a with
      | eq s t => exact elimAtom_elim2_of _ har Shape.eq (fun P h => by cases h) s t
      | ord o s t => exact elimAtom_elim2_of _ har (Shape.ord o) (fun P h => by cases h) s t
      | rel P ts =>
          have hb := terms_phi2D ψ _ ha
          match ts, hb, ha with
          | [], _, _ => exact ElimAtom.done _ (by ext d; simp [Atom.consts, Atom.terms])
          | [t], _, _ => exact elimAtom_elim1 P t
          | [s, t], _, ha =>
              exact elimAtom_elim2_of _ har (Shape.rel P)
                (fun Q hQ => by cases hQ; exact ⟨[s, t], ha, rfl⟩) s t
          | _ :: _ :: _ :: _, hb, _ => simp [Atom.terms] at hb
  | neg φ ih => intro h; exact Elim.neg _ _ (ih h)
  | and φ χ ih₁ ih₂ =>
      intro h
      exact Elim.and _ _ _ _ (ih₁ fun a ha => h a (Or.inl ha)) (ih₂ fun a ha => h a (Or.inr ha))
  | or φ χ ih₁ ih₂ =>
      intro h
      exact Elim.or _ _ _ _ (ih₁ fun a ha => h a (Or.inl ha)) (ih₂ fun a ha => h a (Or.inr ha))
  | ex v φ ih => intro h; exact Elim.ex _ _ _ (ih h)
  | all v φ ih => intro h; exact Elim.all _ _ _ (ih h)
  | exGe n v φ ih => intro h; exact Elim.exGe _ _ _ _ (ih h)

/-- The conjuncts added by Step 3 begin with a quantifier. -/
theorem addedList_shape {μ : Type} (cs : List ℕ) (σ : Formula (μ ⊕ ℕ) ℕ)
    (h : σ ∈ addedList cs) : ∃ v χ, σ = .ex v χ ∨ σ = .all v χ := by
  simp only [addedList, List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
    or_false] at h
  rcases h with ⟨c, _, rfl | rfl⟩ | ⟨c, _, d, _, h⟩
  · exact ⟨_, _, Or.inl rfl⟩
  · exact ⟨_, _, Or.inr rfl⟩
  · split_ifs at h with hcd
    · simp at h
    · rw [List.mem_singleton] at h
      exact ⟨_, _, Or.inr h⟩

/-- Step 3 on a conjunction does not begin with a quantifier. -/
theorem elimF_bigAnd_ne {μ : Type} (l : List (Formula μ ℕ)) (v : Var)
    (χ : Formula (μ ⊕ ℕ) ℕ) :
    elimF (Formula.bigAnd l) ≠ .ex v χ ∧ elimF (Formula.bigAnd l) ≠ .all v χ := by
  cases l <;> simp [Formula.bigAnd, elimF, mapAtoms]

/-- `phi3D ψ` is an output of Step 3 for the output `phi2D ψ` of Step 2. -/
theorem const_phi3D (ψ : Formula ℕ ℕ) : Scott.ConstOutput (phi2D ψ) (phi3D ψ) := by
  have hcs : ∀ c, c ∈ constList ψ ↔ c ∈ (phi2D ψ).consts := fun c => by
    rw [consts_phi2D, mem_constList]
  classical
  unfold phi3D
  refine ⟨elimF (phi2D ψ), elim_of_phi2D ψ _ fun _ h => h, _,
    List.nodup_cons.2 ⟨fun h => ?_, ddL_nodup _ _ List.nodup_nil⟩, fun σ => ?_, rfl⟩
  · rw [mem_ddL] at h
    rcases h with h | h
    · simp at h
    · obtain ⟨v, χ, hv | hv⟩ := addedList_shape _ _ h
      · exact (elimF_bigAnd_ne _ v χ).1 hv
      · exact (elimF_bigAnd_ne _ v χ).2 hv
  · rw [List.mem_cons, mem_ddL, Set.mem_ofPred_eq, mem_addedList _ _ hcs]
    simp

/-- Step 3 on a binary atom has no counting quantifiers. -/
theorem cf_elim2 {ν : Type} (sh : Shape ν) (s t : Term ℕ) : (elim2 sh s t).CountingFree := by
  cases s <;> cases t <;>
    simp only [elim2, mark, Formula.rel, Formula.CountingFree, and_self]
  split_ifs <;> simp [Formula.CountingFree]

/-- Step 3 on an atom has no counting quantifiers. -/
theorem cf_elimAtomFn {ν : Type} (a : Atom ν ℕ) : (elimAtomFn a).CountingFree := by
  cases a with
  | eq s t => exact cf_elim2 .eq s t
  | ord o s t => exact cf_elim2 (.ord o) s t
  | rel P ts =>
      match ts with
      | [] => trivial
      | [t] =>
          cases t <;> simp [elimAtomFn, elim1, mark, Formula.rel, Formula.CountingFree]
      | [s, t] => exact cf_elim2 (.rel P) s t
      | _ :: _ :: _ :: _ => trivial

/-- Step 3 keeps a formula free of counting quantifiers. -/
theorem cf_elimF {ν : Type} (φ : Formula ν ℕ) (h : φ.CountingFree) : (elimF φ).CountingFree := by
  unfold elimF
  induction φ with
  | atom a => exact cf_elimAtomFn a
  | exGe n v φ _ => exact h.elim
  | _ => simp_all [mapAtoms, Formula.CountingFree]

/-- The output of Step 3 has no counting quantifiers when `ψ` has none. -/
theorem cf_phi3D (ψ : Formula ℕ ℕ) (h : ψ.CountingFree) : (phi3D ψ).CountingFree := by
  classical
  unfold phi3D
  rw [FormulaFacts.countingFree_bigAnd]
  intro σ hσ
  rcases List.mem_cons.1 hσ with rfl | hσ
  · refine cf_elimF _ ?_
    unfold phi2D
    rw [FormulaFacts.countingFree_bigAnd]
    intro τ hτ
    rw [mem_ddL] at hτ
    rcases hτ with hτ | hτ
    · simp at hτ
    · rcases (mem_l2 ψ τ).1 hτ with rfl | ⟨γ, _, ρ, _, rfl⟩
      · exact (Scott.countingFree_hat ψ).2 h
      · simp [heart, Formula.iff, Formula.imp, Lax238815.ArityReduction.fresh, Formula.rel,
          Formula.CountingFree]
  · rw [mem_ddL] at hσ
    rcases hσ with hσ | hσ
    · simp at hσ
    · simp only [addedList, List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
        or_false] at hσ
      rcases hσ with ⟨c, _, rfl | rfl⟩ | ⟨c, _, d, _, h⟩
      · simp [someMark, mark, Formula.rel, Formula.CountingFree]
      · simp [oneMark, mark, Formula.rel, Formula.imp, Formula.eq, Formula.CountingFree]
      · split_ifs at h with hcd
        · simp at h
        · rw [List.mem_singleton] at h
          subst h
          simp [apartMarks, mark, Formula.rel, Formula.CountingFree]

/-- Steps 2 to 4 and the numbering, as a function on tokens computable in polynomial time:
on the tokens of a sentence without counting quantifiers it writes the numbered output of the
three steps. -/
theorem steps_core : ∃ D : List Token → List Token, PolyTime D ∧
    ∀ ψ : Formula ℕ ℕ, ψ.CountingFree →
      ∃ (φ₂ : Formula (ℕ ⊕ Atom ℕ ℕ) ℕ) (φ₃ : Formula ((ℕ ⊕ Atom ℕ ℕ) ⊕ ℕ) ℕ)
        (φ₄ : Formula (Name ((ℕ ⊕ Atom ℕ ℕ) ⊕ ℕ) ℕ) ℕ)
        (f : Name ((ℕ ⊕ Atom ℕ ℕ) ⊕ ℕ) ℕ → ℕ),
        Scott.ArityOutput ψ φ₂ ∧ Scott.ConstOutput φ₂ φ₃ ∧ Scott.QuantOutput φ₃ φ₄ ∧
          Set.InjOn f {P | ∃ n, (P, n) ∈ φ₄.preds} ∧ D (tokens ψ) = tokens (number f id φ₄) := by
  obtain ⟨B₁, hB₁⟩ := polyTime_length_le pt_wl2
  obtain ⟨B₂, hB₂⟩ := polyTime_length_le pt_wad
  refine ⟨fun T => step4W (stepsD B₁ B₂ T), polyTime_comp (g := step4W) (pt_stepsD B₁ B₂)
    pt_step4W, fun ψ hψ => ?_⟩
  obtain ⟨φ₄, f, hq, hf, he⟩ := step4_formula fnum fnum_injective (phi3D ψ) (cf_phi3D ψ hψ)
  refine ⟨phi2D ψ, phi3D ψ, φ₄, f, arity_phi2D ψ, const_phi3D ψ, hq, hf, ?_⟩
  show step4W (stepsD B₁ B₂ (tokens ψ)) = _
  rw [stepsD_tokens B₁ B₂ hB₁ hB₂,
    step4W_tokens _ ((FormulaFacts.countingFree_number _ _ _).2 (cf_phi3D ψ hψ)), he]

/-! ### Steps 1 to 4 on tokens -/

/-- Steps 1 to 4 and the numbering, as a function of the tokens of the input and of the
guessed tokens, computable in polynomial time: for every guessed list of tokens it writes an
output of the four steps for some guess, and every guess is reached by a polynomially bounded
list of guessed tokens. -/
theorem steps_tokens (O : Set OrdSym) : ∃ S : List Token → List Token → List Token,
    PolyTime (fun z : List (Token ⊕ Token) => S (lefts z) (rights z)) ∧
    ∃ B : Polynomial ℕ, ∀ φ : Formula ℕ ℕ, φ ∈ (FO2 O : Set (Formula ℕ ℕ)) →
      (∀ Y, ∃ (r : ℕ → ℕ) (ψ : Formula ℕ ℕ), IsGuess φ r ∧ Scott.RunOutput φ r ψ ∧
        S (tokens φ) Y = tokens ψ) ∧
      (∀ r : ℕ → ℕ, IsGuess φ r → ∃ (Y : List Token) (ψ : Formula ℕ ℕ),
        Y.length ≤ B.eval (code φ).length ∧ Scott.RunOutput φ r ψ ∧
          S (tokens φ) Y = tokens ψ) := by
  obtain ⟨D, hD, hDψ⟩ := steps_core
  refine ⟨fun T Y => D (renW T (clean T Y)), ?_, bnd, fun φ hφ => ⟨fun Y => ?_, fun r hr => ?_⟩⟩
  · exact polyTime_comp (pt_renW polyTime_lefts (pt_clean polyTime_lefts polyTime_rights)) hD
  · obtain ⟨φ₂, φ₃, φ₄, f, h2, h3, h4, hf, hout⟩ :=
      hDψ _ ((FormulaFacts.countingFree_ren (guessOf (tokens φ) Y) φ).2 hφ.2)
    refine ⟨guessOf (tokens φ) Y, _, guessOf_isGuess φ Y, ⟨φ₂, φ₃, φ₄, f, h2, h3, h4, hf, rfl⟩,
      ?_⟩
    simp only
    rw [renW_tokens φ _ (guessOf (tokens φ) Y) (fun c _ => guessOf_lookup φ _ c), hout]
  · obtain ⟨φ₂, φ₃, φ₄, f, h2, h3, h4, hf, hout⟩ :=
      hDψ _ ((FormulaFacts.countingFree_ren r φ).2 hφ.2)
    refine ⟨tableT φ r, _, ?_, ⟨φ₂, φ₃, φ₄, f, h2, h3, h4, hf, rfl⟩, ?_⟩
    · have := run_table φ r hr
      rw [length_bits] at this
      omega
    · simp only
      rw [clean_table φ r hr, renW_tokens φ _ r (fun c hc => lookup_table φ r c hc), hout]

/-! ### The procedure -/

/-- The procedure on the encoded pair `z` of the input and of the guessed bits: the
one-element check on the guessed truth values before the first `neg`, and if it fails,
Steps 1 to 4 on the guessed tokens after it. -/
def runS (S : List Token → List Token → List Token) (z : Word) : Word :=
  if evalB z.length (dec (pairFst z)) (beforeSep isNegT (dec (pairSnd z))) = true then
    code Scott.trivialOutput
  else (S (dec (pairFst z)) (afterSep isNegT (dec (pairSnd z)))).flatMap Token.bits

/-- The procedure `runS S` is computable in polynomial time if `S` is. -/
theorem pt_runS {S : List Token → List Token → List Token}
    (hS : PolyTime (fun z : List (Token ⊕ Token) => S (lefts z) (rights z))) :
    PolyTime (runS S) := by
  have hx : PolyTime (fun z => dec (pairFst z)) :=
    polyTime_comp (g := dec) polyTime_pairFst pt_dec
  have hy : PolyTime (fun z => dec (pairSnd z)) :=
    polyTime_comp (g := dec) polyTime_pairSnd pt_dec
  have hc : PolyTime (fun z : Word =>
      [evalB z.length (dec (pairFst z)) (beforeSep isNegT (dec (pairSnd z)))]) :=
    polyTime_of_eq (pt_evalB X hx (polyTime_comp hy (polyTime_beforeSep isNegT)))
      fun z => by simp
  have hs : PolyTime (fun z : Word =>
      S (dec (pairFst z)) (afterSep isNegT (dec (pairSnd z)))) :=
    polyTime_of_eq (polyTime_comp (polyTime_tagged hx
      (polyTime_comp hy (polyTime_afterSep isNegT))) hS) fun z => by simp
  exact pt_if _ hc (polyTime_const _) (polyTime_comp (g := List.flatMap Token.bits) hs pt_enc)

/-- The bound on the guessed bits of the procedure, from the bound `B` of Steps 1 to 4. -/
noncomputable def bndS (B : Polynomial ℕ) : Polynomial ℕ := C 5 * B + C 3 * X + C 5

/-- The evaluation of the procedure on a code reads the one-element check correctly. -/
theorem evalB_run (φ : Formula ℕ ℕ) (hφ : φ.CountingFree) (y : Word) :
    evalB (Lax434930.Certificates.pair (code φ) y).length (dec (code φ))
      (beforeSep isNegT (dec y)) = evalOne (mOf (beforeSep isNegT (dec y))) φ := by
  rw [dec_code]
  refine evalB_tokens _ φ hφ _ ?_
  have h1 : (beforeSep isNegT (dec y)).length ≤ (dec y).length := by
    simp only [beforeSep]
    exact (List.takeWhile_sublist _).length_le
  have h2 := length_dec_le y
  have h3 := length_lexemes_le φ
  have h4 : (code φ).length = 5 * (tokens φ).length := length_bits _
  rw [length_pair]
  omega

/-- The one-element check, then Steps 1 to 4 and the numbering, as one procedure on codes. -/
theorem step1_proc (O : Set OrdSym) :
    ∃ T : Procedure, ∀ φ : Formula ℕ ℕ, φ ∈ (FO2 O : Set (Formula ℕ ℕ)) →
      (∀ y, T.IsRun (code φ) y → ∃ ψ : Formula ℕ ℕ, T.output (code φ) y = code ψ ∧
        ((Scott.OneModel O φ ∧ ψ = Scott.trivialOutput) ∨
          ∃ r : ℕ → ℕ, IsGuess φ r ∧ Scott.RunOutput φ r ψ)) ∧
      (Scott.OneModel O φ → ∃ y : Word, T.IsRun (code φ) y ∧
        T.output (code φ) y = code Scott.trivialOutput) ∧
      (¬ Scott.OneModel O φ → ∀ r : ℕ → ℕ, IsGuess φ r → ∃ (y : Word) (ψ : Formula ℕ ℕ),
        T.IsRun (code φ) y ∧ Scott.RunOutput φ r ψ ∧ T.output (code φ) y = code ψ) := by
  obtain ⟨S, hS, B, hB⟩ := steps_tokens O
  refine ⟨⟨runS S, pt_runS hS, bndS B⟩, fun φ hφ => ⟨fun y _ => ?_, fun h1 => ?_,
    fun h1 r hr => ?_⟩⟩
  · simp only [Procedure.output]
    unfold runS
    rw [pairFst_pair, pairSnd_pair, evalB_run φ hφ.2 y]
    by_cases he : evalOne (mOf (beforeSep isNegT (dec y))) φ = true
    · rw [if_pos he]
      exact ⟨_, rfl, Or.inl ⟨(oneModel_iff O φ hφ).2 ⟨_, he⟩, rfl⟩⟩
    · rw [if_neg he]
      obtain ⟨r, ψ, hr, hrun, hψ⟩ := (hB φ hφ).1 (afterSep isNegT (dec y))
      rw [dec_code, hψ]
      exact ⟨ψ, rfl, Or.inr ⟨r, hr, hrun⟩⟩
  · obtain ⟨m, hm⟩ := (oneModel_iff O φ hφ).1 h1
    refine ⟨(oneGuess m φ ++ [Token.neg]).flatMap Token.bits, ?_, ?_⟩
    · have h2 := length_oneGuess m φ
      have h4 : (code φ).length = 5 * (tokens φ).length := length_bits _
      simp only [Procedure.IsRun, bndS, eval_add, eval_mul, eval_C, eval_X, length_bits,
        List.length_append, List.length_singleton]
      omega
    · simp only [Procedure.output]
      unfold runS
      rw [pairFst_pair, pairSnd_pair, evalB_run φ hφ.2, dec_bits,
        beforeSep_append_cons _ (isNegT_oneGuess m φ) rfl]
      have : evalOne (mOf (oneGuess m φ)) φ = evalOne m φ :=
        evalOne_congr _ _ φ fun P ts ha => mOf_oneGuess m φ P ts ha
      rw [if_pos (this.trans hm)]
  · obtain ⟨Y, ψ, hY, hrun, hψ⟩ := (hB φ hφ).2 r hr
    refine ⟨(Token.neg :: Y).flatMap Token.bits, ψ, ?_, hrun, ?_⟩
    · simp only [Procedure.IsRun, bndS, eval_add, eval_mul, eval_C, eval_X, length_bits,
        List.length_cons]
      omega
    · simp only [Procedure.output]
      unfold runS
      have hb : beforeSep isNegT (dec ((Token.neg :: Y).flatMap Token.bits)) = [] := by
        rw [dec_bits]; rfl
      have ha : afterSep isNegT (dec ((Token.neg :: Y).flatMap Token.bits)) = Y := by
        rw [dec_bits]; rfl
      rw [pairFst_pair, pairSnd_pair, evalB_run φ hφ.2, hb]
      have hf : evalOne (mOf []) φ = false := by
        rw [Bool.eq_false_iff]
        intro h
        exact h1 ((oneModel_iff O φ hφ).2 ⟨_, h⟩)
      rw [hf, if_neg (by simp), ha, dec_code, hψ]
      rfl

end Scott

/-- Paper: "The procedure first guesses a one-element ordered structure over the signature
of φ, i.e. one truth value for every auxiliary predicate. If it satisfies φ, the output is
∀x∀y ⊤. Otherwise, four steps follow, each in polynomial time; only the first of them is
nondeterministic."
In Step 3 the procedure replaces an atom with a constant by means of a variable that does
not occur in it. There is one by the paper's "Now every predicate has arity 1 or 2, so an
atom with a constant lacks at least one of the variables": the first clause is stated for
the conjuncts of the output of Step 2, the second for every atom over the predicates of the
current sentence, so also for the atoms that arise during the replacements. This reading
gives the statements cited below.
The clause "only the first of them is nondeterministic" is not stated: the proof does not
use it.
Paper uses: Lax238815.ConstantElimination.now_arity, Lax238815.ConstantElimination.lacks_variable
-/
theorem Scott.step1 (O : Set OrdSym) :
    ∃ T : Procedure, ∀ φ : Formula ℕ ℕ, φ ∈ (FO2 O : Set (Formula ℕ ℕ)) →
      (∀ y, T.IsRun (code φ) y → ∃ ψ : Formula ℕ ℕ, T.output (code φ) y = code ψ ∧
        ((Scott.OneModel O φ ∧ ψ = Scott.trivialOutput) ∨
          ∃ r : ℕ → ℕ, IsGuess φ r ∧ Scott.RunOutput φ r ψ)) ∧
      (Scott.OneModel O φ → ∃ y : Word, T.IsRun (code φ) y ∧
        T.output (code φ) y = code Scott.trivialOutput) ∧
      (¬ Scott.OneModel O φ → ∀ r : ℕ → ℕ, IsGuess φ r → ∃ (y : Word) (ψ : Formula ℕ ℕ),
        T.IsRun (code φ) y ∧ Scott.RunOutput φ r ψ ∧ T.output (code φ) y = code ψ) := by
  exact Scott.step1_proc O

/-- Paper: "As every structure matches exactly one guess, this is faithful even if we
require that distinct constants of the output denote distinct elements."
Like the cited statement, this covers one-element domains as well, which the paper says in
the proof of Corollary A.2: "None of the three steps needs a second element in the domain".
Paper uses: Lax238815.EqualConstants.equal_constants -/
theorem Scott.step2 (O : Set OrdSym) (φ : Formula ν κ)
    (hφ : φ ∈ (C2 O : Set (Formula ν κ))) :
    ∀ (A : Type) [Finite A], 1 ≤ Nat.card A →
      (ModelOn O A φ ↔ ∃ r : κ → κ, IsGuess φ r ∧ DistinctModelOn O A (ren r φ)) := by
  intro A _ hA
  have h := Lax238815.EqualConstants.equal_constants O φ hφ A hA
  exact h.trans ⟨fun ⟨r, hr⟩ => ⟨r.1, r.2, hr⟩, fun ⟨r, hr, hd⟩ => ⟨⟨r, hr⟩, hd⟩⟩

/-- Paper: "Every ordered model of φ becomes one of the output once we interpret the
predicates P_γ as intended. Conversely, let 𝔅 be an ordered model of the output. [...] By
induction on subformulae, 𝔄 ⊨ φ follows from 𝔅 ⊨ ∀x∀y φ̂." The two directions make Step 2
faithful, as the proof announces for all four steps.
Like the cited statement, this covers one-element domains as well, which the paper says in
the proof of Corollary A.2: "None of the three steps needs a second element in the domain".
Paper uses: Lax238815.ArityFaithful.arity_faithful -/
theorem Scott.step3 (O : Set OrdSym) (φ : Formula ν κ)
    (hφ : φ ∈ (C2 O : Set (Formula ν κ))) (φ₂ : Formula (ν ⊕ Atom ν κ) κ)
    (h₂ : Scott.ArityOutput φ φ₂) :
    ∀ (A : Type) [Finite A], 1 ≤ Nat.card A →
      (DistinctModelOn O A φ ↔ DistinctModelOn O A φ₂) := by
  intro A _ hA
  obtain ⟨l, _, hl, rfl⟩ := h₂
  have hconsts : (Formula.bigAnd l).consts = φ.consts := by
    ext c
    constructor
    · rintro ⟨a, ha, hca⟩
      obtain ⟨σ, hσ, haσ⟩ := (FormulaFacts.mem_atoms_bigAnd l a).1 ha
      rcases (hl σ).1 hσ with rfl | ⟨γ, _, ρ, hρ, rfl⟩
      · obtain ⟨b, hb, hab⟩ := (FormulaFacts.mem_atoms_hat φ a).1 haσ
        exact ⟨b, hb, Scott.consts_hatAtom b a hab c hca⟩
      · exact Scott.consts_heart φ γ ρ hρ a haσ c hca
    · rintro ⟨b, hb, hcb⟩
      rcases Scott.const_in_output φ b hb c hcb with ⟨a, ha, hca⟩ | ⟨γ, hγ, ρ, hρ, a, ha, hca⟩
      · exact ⟨a, (FormulaFacts.mem_atoms_bigAnd l a).2
          ⟨_, (hl _).2 (Or.inl rfl), ha⟩, hca⟩
      · exact ⟨a, (FormulaFacts.mem_atoms_bigAnd l a).2
          ⟨_, (hl _).2 (Or.inr ⟨γ, hγ, ρ, hρ, rfl⟩), ha⟩, hca⟩
  have h := Lax238815.ArityFaithful.arity_faithful O φ hφ A hA
  refine h.trans ⟨?_, ?_⟩
  · rintro ⟨_, 𝔅, h𝔅⟩
    refine ⟨𝔅, h𝔅.ordered, (FormulaFacts.models_bigAnd 𝔅 l).2 fun σ hσ => ?_, ?_⟩
    · rcases (hl σ).1 hσ with rfl | ⟨γ, hγ, ρ, hρ, rfl⟩
      · exact h𝔅.hat
      · exact h𝔅.heart γ hγ ρ hρ
    · rw [hconsts]
      exact h𝔅.distinct
  · rintro ⟨𝔅, hord, hmod, hdist⟩
    have hall := (FormulaFacts.models_bigAnd 𝔅 l).1 hmod
    rw [hconsts] at hdist
    exact ⟨(), 𝔅, ⟨hord, hdist, hall _ ((hl _).2 (Or.inl rfl)),
      fun γ hγ ρ hρ => hall _ ((hl _).2 (Or.inr ⟨γ, hγ, ρ, hρ, rfl⟩))⟩⟩

/-- Paper: "Now every predicate has arity 1 or 2"
Paper uses: Lax238815.ConstantElimination.now_arity -/
theorem Scott.step4 (φ : Formula ν κ) (φ₂ : Formula (ν ⊕ Atom ν κ) κ)
    (h₂ : Scott.ArityOutput φ φ₂) :
    ∀ p ∈ φ₂.preds, p.2 = 1 ∨ p.2 = 2 := by
  obtain ⟨l, _, hl, rfl⟩ := h₂
  rintro p ⟨ts, hat, hlen⟩
  obtain ⟨σ, hσ, ha⟩ := (FormulaFacts.mem_atoms_bigAnd l _).1 hat
  have hnow := Lax238815.ConstantElimination.now_arity φ
  rcases (hl σ).1 hσ with rfl | ⟨γ, _, ρ, _, rfl⟩
  · exact hnow.1 p ⟨ts, ha, hlen⟩
  · exact hnow.2 γ ρ p ⟨ts, ha, hlen⟩

/-- Paper: "In every model of these conjuncts, we can read off the constants from the
predicates P_c, so the step is faithful."
Like the cited statement, this covers one-element domains as well, which the paper says in
the proof of Corollary A.2: "None of the three steps needs a second element in the domain".
Paper uses: Lax238815.ConstantElimination.constant_elimination -/
theorem Scott.step5 [DecidableEq κ] (O : Set OrdSym) (φ₂ : Formula ν κ)
    (hφ₂ : φ₂ ∈ (C2 O : Set (Formula ν κ))) (har : ∀ p ∈ φ₂.preds, p.2 = 1 ∨ p.2 = 2)
    (φ₃ : Formula (ν ⊕ κ) κ) (h₃ : Scott.ConstOutput φ₂ φ₃) :
    ∀ (A : Type) [Finite A], 1 ≤ Nat.card A →
      (DistinctModelOn O A φ₂ ↔ ModelOn O A φ₃) := by
  intro A _ hA
  obtain ⟨φ', helim, l, _, hl, rfl⟩ := h₃
  have h := Lax238815.ConstantElimination.constant_elimination O φ₂ hφ₂ har φ' helim A hA
  refine h.trans ⟨?_, ?_⟩
  · rintro ⟨_, 𝔅, hord, hmod, hadd⟩
    refine ⟨𝔅, hord, (FormulaFacts.models_bigAnd 𝔅 l).2 fun σ hσ => ?_⟩
    rcases (hl σ).1 hσ with rfl | hσ'
    · exact hmod
    · exact hadd σ hσ'
  · rintro ⟨𝔅, hord, hmod⟩
    have hall := (FormulaFacts.models_bigAnd 𝔅 l).1 hmod
    exact ⟨(), 𝔅, hord, hall φ' ((hl φ').2 (Or.inl rfl)),
      fun σ hσ => hall σ ((hl σ).2 (Or.inr hσ))⟩

/-- Paper: "We are left with a sentence φ without constants whose predicates have arity 1
or 2"
Paper uses: Lax238815.QuantifierElimination.left_with -/
theorem Scott.step6 [DecidableEq κ] (O : Set OrdSym) (φ₂ : Formula ν κ)
    (hφ₂ : φ₂ ∈ (FO2 O : Set (Formula ν κ))) (har : ∀ p ∈ φ₂.preds, p.2 = 1 ∨ p.2 = 2)
    (φ₃ : Formula (ν ⊕ κ) κ) (h₃ : Scott.ConstOutput φ₂ φ₃) :
    φ₃ ∈ (FO2 O : Set (Formula (ν ⊕ κ) κ)) ∧ φ₃.UnaryBinary := by
  obtain ⟨φ', helim, l, _, hl, rfl⟩ := h₃
  have hall : ∀ σ ∈ l, σ ∈ (C2 O : Set (Formula (ν ⊕ κ) κ)) ∧ σ.UnaryBinary ∧
      σ.CountingFree := fun σ hσ => by
    have h := Lax238815.QuantifierElimination.left_with O φ₂ hφ₂.1 har φ' helim σ ((hl σ).1 hσ)
    exact ⟨h.1, h.2.1, h.2.2 hφ₂.2⟩
  refine ⟨⟨FormulaFacts.bigAnd_mem_C2 O l fun σ hσ => (hall σ hσ).1,
    (FormulaFacts.countingFree_bigAnd l).2 fun σ hσ => (hall σ hσ).2.2⟩, ?_, ?_⟩
  · refine Set.eq_empty_iff_forall_notMem.2 fun c hc => ?_
    obtain ⟨a, ha, hca⟩ := hc
    obtain ⟨σ, hσ, haσ⟩ := (FormulaFacts.mem_atoms_bigAnd l a).1 ha
    have h0 : σ.consts = ∅ := (hall σ hσ).2.1.1
    have hmem : c ∈ σ.consts := ⟨a, haσ, hca⟩
    rw [h0] at hmem
    exact hmem
  · rintro p ⟨ts, hat, hlen⟩
    obtain ⟨σ, hσ, haσ⟩ := (FormulaFacts.mem_atoms_bigAnd l _).1 hat
    exact (hall σ hσ).2.1.2 p ⟨ts, haσ, hlen⟩

/-- Paper: "Every structure expands in exactly one way to a model of the sentences set
aside, and there φ₀ is equivalent to φ, whatever the values of x and y. So the conjunction
of ∀x∀y φ₀ and of the sentences set aside is a faithful output. After renaming and
regrouping, it reads ∀x∀y χ ∧ ⋀_{i<m} ∀x∃y η_i with χ and η_i quantifier-free. Over domains
with at least two elements, ∀x∃y η_i is equivalent to ∀x∃y (x ≠ y ∧ χ_i) for
χ_i := η_i(x, x) ∨ η_i(x, y)." Hence Step 4 is faithful, from its input to the sentence in
Scott normal form, as the proof announces for all four steps.
Paper uses: Lax238815.Regrouping.step_four_faithful -/
theorem Scott.step7 (O : Set OrdSym) (φ₃ : Formula ν κ)
    (hφ₃ : φ₃ ∈ (FO2 O : Set (Formula ν κ))) (hub : φ₃.UnaryBinary)
    (φ₄ : Formula (Name ν κ) κ) (h₄ : Scott.QuantOutput φ₃ φ₄) :
    ∀ (A : Type) [Finite A], 2 ≤ Nat.card A → (ModelOn O A φ₃ ↔ ModelOn O A φ₄) := by
  intro A _ hA
  obtain ⟨φ₀, l, hrun, rfl⟩ := h₄
  have h := Lax238815.Regrouping.step_four_faithful O φ₃ hφ₃ hub φ₀ l hrun A hA
  exact h.trans ⟨fun ⟨_, hm⟩ => hm, fun hm => ⟨(), hm⟩⟩

/-- Paper: "Replacing the former by the latter and adding one such conjunct with χ_m := ⊤,
which rules out one-element models, yields Scott normal form."
Paper uses: Lax238815.Regrouping.yields_normal_form, Lax238815.Regrouping.no_one_element_model
-/
theorem Scott.step8 (O : Set OrdSym) (φ₃ : Formula ν κ)
    (hφ₃ : φ₃ ∈ (FO2 O : Set (Formula ν κ))) (hub : φ₃.UnaryBinary)
    (φ₄ : Formula (Name ν κ) κ) (h₄ : Scott.QuantOutput φ₃ φ₄) :
    InNormalForm O φ₄ ∧ ∀ (A : Type) [Finite A], Nat.card A = 1 → ¬ ModelOn O A φ₄ := by
  obtain ⟨φ₀, l, hrun, rfl⟩ := h₄
  refine ⟨⟨l.length + 1, chi φ₀ l, chis l,
    Lax238815.Regrouping.yields_normal_form O φ₃ hφ₃ hub φ₀ l hrun, rfl⟩, ?_⟩
  rintro A _ hA ⟨𝔄', _, hmod⟩
  exact Lax238815.Regrouping.no_one_element_model hA O φ₃ hφ₃ hub φ₀ l hrun 𝔄' hmod

/-- Not in the paper: the output of Step 1 is again a sentence of `FO²[O]`, since replacing
constants by constants changes neither the free variables nor the distinguished symbols nor
the quantifiers.
Paper uses: none -/
theorem Scott.ren_mem (O : Set OrdSym) (φ : Formula ν κ)
    (hφ : φ ∈ (FO2 O : Set (Formula ν κ))) (r : κ → κ) :
    ren r φ ∈ (FO2 O : Set (Formula ν κ)) := by
  obtain ⟨⟨hsent, hord⟩, hcf⟩ := hφ
  refine ⟨⟨?_, ?_⟩, (FormulaFacts.countingFree_ren r φ).2 hcf⟩
  · show (ren r φ).freeVars = ∅
    rw [FormulaFacts.freeVars_ren]
    exact hsent
  · rintro o ⟨s, t, hst⟩
    obtain ⟨b, hb, hab⟩ := (FormulaFacts.mem_atoms_ren r φ _).1 hst
    cases b with
    | eq s' t' => simp [renAtom] at hab
    | ord o' s' t' =>
      simp only [renAtom, Atom.ord.injEq] at hab
      exact hord ⟨s', t', hab.1 ▸ hb⟩
    | rel P ts => simp [renAtom] at hab

/-- Not in the paper: the output of Step 2 is again a sentence of `FO²[O]`, since `φ̂` has
the free variables, the distinguished symbols and the quantifiers of `φ`, and the sentences
`(♥)` have no distinguished symbols and no counting quantifiers.
Paper uses: none -/
theorem Scott.arity_mem (O : Set OrdSym) (φ : Formula ν κ)
    (hφ : φ ∈ (FO2 O : Set (Formula ν κ))) (φ₂ : Formula (ν ⊕ Atom ν κ) κ)
    (h₂ : Scott.ArityOutput φ φ₂) :
    φ₂ ∈ (FO2 O : Set (Formula (ν ⊕ Atom ν κ) κ)) := by
  obtain ⟨l, _, hl, rfl⟩ := h₂
  obtain ⟨⟨_, hord⟩, hcf⟩ := hφ
  refine FormulaFacts.bigAnd_mem_FO2 O l fun σ hσ => ?_
  rcases (hl σ).1 hσ with rfl | ⟨γ, _, ρ, _, rfl⟩
  · refine ⟨⟨Scott.freeVars_all_all _, ?_⟩, ?_⟩
    · rintro o ⟨s, t, hst⟩
      obtain ⟨b, hb, hab⟩ := (FormulaFacts.mem_atoms_hat φ _).1 hst
      have hbo := Scott.ord_of_hatAtom b o s t hab
      exact hord ⟨s, t, hbo ▸ hb⟩
    · exact (Scott.countingFree_hat φ).2 hcf
  · refine ⟨⟨Scott.freeVars_all_all _, ?_⟩, ?_⟩
    · rintro o ⟨s, t, hst⟩
      rw [StepsOnTokens.atoms_heart] at hst
      rcases hst with h | h <;> simp at h
    · simp [heart, Formula.iff, Formula.imp, Lax238815.ArityReduction.fresh, Formula.rel,
        Formula.CountingFree]

/-- Not in the paper: the code of a sentence needs numbers as predicate names, and numbering
the names of a sentence, distinct names by distinct numbers, changes its models only by
renaming their predicates.
Paper uses: none -/
theorem Scott.number_modelOn (O : Set OrdSym) (f : ν → ℕ) (φ : Formula ν ℕ)
    (hf : Set.InjOn f {P | ∃ n, (P, n) ∈ φ.preds}) (A : Type) :
    ModelOn O A φ ↔ ModelOn O A (number f id φ) := by
  constructor
  · rintro ⟨𝔄, hord, hmod⟩
    let 𝔅 : Struct ℕ ℕ A :=
      { rel := fun n as => ∃ P, (∃ k, (P, k) ∈ φ.preds) ∧ f P = n ∧ 𝔄.rel P as
        const := 𝔄.const
        ord := 𝔄.ord }
    refine ⟨𝔅, hord, fun g => (FormulaFacts.sat_number f 𝔄 𝔅 rfl rfl φ ?_ g).2 (hmod g)⟩
    intro P ts hP as
    have hPn : P ∈ {P | ∃ n, (P, n) ∈ φ.preds} := ⟨ts.length, ts, hP, rfl⟩
    constructor
    · rintro ⟨P', hP', hfP, hrel⟩
      have hPP : P' = P := hf hP' hPn hfP
      rw [← hPP]
      exact hrel
    · intro hrel
      exact ⟨P, hPn, rfl, hrel⟩
  · rintro ⟨𝔅, hord, hmod⟩
    let 𝔄 : Struct ν ℕ A :=
      { rel := fun P as => 𝔅.rel (f P) as
        const := 𝔅.const
        ord := 𝔅.ord }
    exact ⟨𝔄, hord, fun g => (FormulaFacts.sat_number f 𝔄 𝔅 rfl rfl φ (fun _ _ _ _ => Iff.rfl) g).1
      (hmod g)⟩

/-- Not in the paper: numbering the predicate names of a sentence in Scott normal form gives
a sentence in Scott normal form.
Paper uses: none -/
theorem Scott.number_normal_form (O : Set OrdSym) (f : ν → ℕ) (φ : Formula ν ℕ)
    (hφ : InNormalForm O φ) :
    InNormalForm O (number f id φ) := by
  obtain ⟨m, χ, χs, ⟨hχ, hχs, hmem, hub⟩, rfl⟩ := hφ
  refine ⟨m, number f id χ, fun i => number f id (χs i), ⟨?_, ?_, ?_, ?_⟩,
    Scott.number_scott f id χ χs⟩
  · exact (FormulaFacts.quantifierFree_number f id χ).2 hχ
  · exact fun i => (FormulaFacts.quantifierFree_number f id (χs i)).2 (hχs i)
  · rw [← Scott.number_scott]
    exact Scott.number_mem_FO2 O f id _ hmem
  · rw [← Scott.number_scott]
    exact Scott.number_unaryBinary f id _ hub

/-- Not in the paper: the sentence `∀x∀y ⊤` is in Scott normal form, with no existential
conjuncts, and it has a finite ordered model, namely any ordered structure with one element.
Paper uses: none -/
theorem Scott.trivial_output (O : Set OrdSym) :
    InNormalForm O Scott.trivialOutput ∧ FinSat O Scott.trivialOutput := by
  constructor
  · refine ⟨0, Formula.verum, fun _ => Formula.verum, ⟨trivial, fun _ => trivial, ?_, ?_⟩, rfl⟩
    · show Scott.trivialOutput ∈ (FO2 O : Set (Formula ℕ ℕ))
      rw [Scott.trivialOutput_eq]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · show Formula.freeVars _ = ∅
        simp [Formula.freeVars]
      · rintro o ⟨s, t, hst⟩
        simp [Formula.atoms] at hst
      · simp [Formula.CountingFree]
    · show Scott.trivialOutput.UnaryBinary
      rw [Scott.trivialOutput_eq]
      constructor
      · refine Set.eq_empty_iff_forall_notMem.2 ?_
        rintro c ⟨a, ha, _⟩
        simp [Formula.atoms] at ha
      · rintro p ⟨ts, hat, _⟩
        simp [Formula.atoms] at hat
  · let 𝔄 : Struct ℕ ℕ Unit :=
      { rel := fun _ _ => True
        const := fun _ => ()
        ord := fun o _ _ => match o with
          | .le _ => True
          | .succ _ => False }
    have hlin : IsLinOrd (fun _ _ : Unit => True) :=
      ⟨fun _ => trivial, fun _ _ _ _ => rfl, fun _ _ _ _ _ => trivial, fun _ _ => Or.inl trivial⟩
    refine ⟨Unit, inferInstance, inferInstance, 𝔄, ⟨fun i _ => hlin, fun i _ => ?_⟩, ?_⟩
    · refine ⟨fun _ _ => True, hlin, ?_, fun _ => rfl⟩
      funext a b
      simp [𝔄, succOf, strict]
    · intro g
      rw [Scott.trivialOutput_eq]
      simp [Struct.Sat]

/-- Not in the paper: the paper does not count the size of the outputs; it says that every
step takes polynomial time. In the size of the statement a name counts one, whatever its
length in the code, so the bound is counted step by step: Step 1 keeps the size, Step 2 adds
at most `|Γ⁺| · (|C| + 2)²` sentences `(♥)` of constant size, Step 3 adds a constant per
occurrence of a constant and a constant per pair of constants, and Step 4 sets aside at most
one sentence per quantifier, each no larger than twice the current sentence.
Paper uses: Lax238815.ArityReduction.gammaPlus_card -/
theorem Scott.polynomial_size :
    ∃ c d : ℕ, (∀ φ : Formula ℕ ℕ, Scott.trivialOutput.size ≤ c * φ.size ^ d) ∧
      ∀ (φ : Formula ℕ ℕ) (r : ℕ → ℕ) (ψ : Formula ℕ ℕ),
        Scott.RunOutput φ r ψ → ψ.size ≤ c * φ.size ^ d := by
  have hB₂ : ∀ n : ℕ, 1 ≤ n →
      1 + (1 + n * (n + 2) ^ 2 * ((n + 2) * (n + 2))) * (1 + (3 * n + 21)) ≤ 2051 * n ^ 6 := by
    intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    zify
    rw [← sub_nonneg]
    ring_nf
    positivity
  have hB₃ : ∀ n : ℕ, 1 ≤ n →
      1 + (1 + (2 * n + n * n)) * (1 + (6 * n + 14)) ≤ 85 * n ^ 3 := by
    intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    zify
    rw [← sub_nonneg]
    ring_nf
    positivity
  have hB₄ : ∀ n : ℕ, 1 ≤ n →
      5 + (1 + (2 * n + 1) * (1 + (2 * n + 4))) +
        (1 + (2 * n + 1) * (1 + (2 * (2 * n) + 9 + 9))) ≤ 97 * n ^ 2 := by
    intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    zify
    rw [← sub_nonneg]
    ring_nf
    positivity
  refine ⟨97 * (85 * 2051 ^ 3) ^ 2, 36, fun φ => ?_, fun φ r ψ hψ => ?_⟩
  · have h1 : 1 ≤ φ.size ^ 36 := Nat.one_le_pow _ _ (FormulaFacts.one_le_size φ)
    have h2 : Scott.trivialOutput.size = 7 := by
      rw [Scott.trivialOutput_eq]
      rfl
    rw [h2]
    calc 7 ≤ 97 * (85 * 2051 ^ 3) ^ 2 * 1 := by norm_num
      _ ≤ 97 * (85 * 2051 ^ 3) ^ 2 * φ.size ^ 36 := Nat.mul_le_mul_left _ h1
  · obtain ⟨φ₂, φ₃, φ₄, f, h₂, h₃, h₄, _, rfl⟩ := hψ
    have hren : (ren r φ).size = φ.size := FormulaFacts.size_ren r φ
    have s₂ : φ₂.size ≤ 2051 * φ.size ^ 6 := by
      have h := Scott.arity_size (ren r φ) φ₂ h₂
      rw [hren] at h
      exact h.trans (hB₂ _ (FormulaFacts.one_le_size φ))
    have s₃ : φ₃.size ≤ 85 * φ₂.size ^ 3 :=
      (Scott.const_size φ₂ φ₃ h₃).trans (hB₃ _ (FormulaFacts.one_le_size φ₂))
    have s₄ : φ₄.size ≤ 97 * φ₃.size ^ 2 :=
      (Scott.quant_size φ₃ φ₄ h₄).trans (hB₄ _ (FormulaFacts.one_le_size φ₃))
    rw [FormulaFacts.size_number]
    calc φ₄.size ≤ 97 * φ₃.size ^ 2 := s₄
      _ ≤ 97 * (85 * φ₂.size ^ 3) ^ 2 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left s₃ 2)
      _ ≤ 97 * (85 * (2051 * φ.size ^ 6) ^ 3) ^ 2 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left s₂ 3)) 2)
      _ = 97 * (85 * 2051 ^ 3) ^ 2 * φ.size ^ 36 := by ring

/--
---
conclusion: Lax238815.Scott.scott
assumptions:
  - Lax238815.EqualConstants.equal_constants
  - Lax238815.ArityReduction.gammaPlus_card
  - Lax238815.ArityFaithful.arity_faithful
  - Lax238815.ConstantElimination.now_arity
  - Lax238815.ConstantElimination.lacks_variable
  - Lax238815.ConstantElimination.constant_elimination
  - Lax238815.QuantifierElimination.left_with
  - Lax238815.Regrouping.yields_normal_form
  - Lax238815.Regrouping.no_one_element_model
  - Lax238815.Regrouping.step_four_faithful
---
The procedure guesses a one-element ordered structure and outputs `∀x∀y ⊤` if it satisfies
`φ`; otherwise it runs the four steps. Each step is faithful on every finite domain with at
least two elements, and the last one outputs sentences in Scott normal form without
one-element models, so `φ` has a finite ordered model if and only if the output of some run
has one.
-/
theorem Scott (O : Set OrdSym) (_hO : O.Finite) :
    ∃ (T : Procedure) (c d : ℕ),
      ∀ φ : Formula ℕ ℕ, φ ∈ (FO2 O : Set (Formula ℕ ℕ)) →
        (∀ y, T.IsRun (code φ) y →
          ∃ ψ : Formula ℕ ℕ, T.output (code φ) y = code ψ ∧
            InNormalForm O ψ ∧ ψ.size ≤ c * φ.size ^ d) ∧
        (FinSat O φ ↔
          ∃ (y : Word) (ψ : Formula ℕ ℕ),
            T.IsRun (code φ) y ∧ T.output (code φ) y = code ψ ∧ FinSat O ψ) := by
  -- not in the paper: the procedure and the constants are chosen before the sentence
  obtain ⟨c, d, hsize0, hsize⟩ := Lax238815Proofs.Scott.polynomial_size
  -- paper: "The procedure first guesses a one-element ordered structure over the signature
  -- of φ, i.e. one truth value for every auxiliary predicate. If it satisfies φ, the output
  -- is ∀x∀y ⊤. Otherwise, four steps follow, each in polynomial time; only the first of
  -- them is nondeterministic."
  obtain ⟨T, h1⟩ := Lax238815Proofs.Scott.step1 O
  refine ⟨T, c, d, fun φ hφ => ?_⟩
  -- paper: "Let φ be an FO²[O]-sentence."
  obtain ⟨hruns, hone, hfour⟩ := h1 φ hφ
  -- paper: "We show that all four steps are faithful, and that the last one outputs
  -- sentences in Scott normal form without one-element models."
  -- Step 1. paper: "As every structure matches exactly one guess, this is faithful even if
  -- we require that distinct constants of the output denote distinct elements."
  have h2 : ∀ (A : Type) [Finite A], 1 ≤ Nat.card A →
      (ModelOn O A φ ↔ ∃ r : ℕ → ℕ, IsGuess φ r ∧ DistinctModelOn O A (ren r φ)) :=
    Lax238815Proofs.Scott.step2 O φ hφ.1
  -- not in the paper: the output of Step 1 is a sentence of FO²[O]
  have hcur1 : ∀ r : ℕ → ℕ, ren r φ ∈ (FO2 O : Set (Formula ℕ ℕ)) :=
    fun r => Lax238815Proofs.Scott.ren_mem O φ hφ r
  -- Step 2. paper: "Every ordered model of φ becomes one of the output once we interpret
  -- the predicates P_γ as intended. Conversely, let 𝔅 be an ordered model of the output.
  -- [...] By induction on subformulae, 𝔄 ⊨ φ follows from 𝔅 ⊨ ∀x∀y φ̂."
  have h3 : ∀ (r : ℕ → ℕ) (φ₂ : Formula (ℕ ⊕ Atom ℕ ℕ) ℕ),
      Lax238815Proofs.Scott.ArityOutput (ren r φ) φ₂ →
        ∀ (A : Type) [Finite A], 1 ≤ Nat.card A →
          (DistinctModelOn O A (ren r φ) ↔ DistinctModelOn O A φ₂) :=
    fun r φ₂ h₂ => Lax238815Proofs.Scott.step3 O (ren r φ) (hcur1 r).1 φ₂ h₂
  -- not in the paper: the output of Step 2 is a sentence of FO²[O]
  have hcur2 : ∀ (r : ℕ → ℕ) (φ₂ : Formula (ℕ ⊕ Atom ℕ ℕ) ℕ),
      Lax238815Proofs.Scott.ArityOutput (ren r φ) φ₂ →
        φ₂ ∈ (FO2 O : Set (Formula (ℕ ⊕ Atom ℕ ℕ) ℕ)) :=
    fun r φ₂ h₂ => Lax238815Proofs.Scott.arity_mem O (ren r φ) (hcur1 r) φ₂ h₂
  -- Step 3. paper: "Now every predicate has arity 1 or 2"
  have h4 : ∀ (r : ℕ → ℕ) (φ₂ : Formula (ℕ ⊕ Atom ℕ ℕ) ℕ),
      Lax238815Proofs.Scott.ArityOutput (ren r φ) φ₂ →
        ∀ p ∈ φ₂.preds, p.2 = 1 ∨ p.2 = 2 :=
    fun r φ₂ h₂ => Lax238815Proofs.Scott.step4 (ren r φ) φ₂ h₂
  -- paper: "In every model of these conjuncts, we can read off the constants from the
  -- predicates P_c, so the step is faithful."
  have h5 : ∀ (r : ℕ → ℕ) (φ₂ : Formula (ℕ ⊕ Atom ℕ ℕ) ℕ)
      (φ₃ : Formula ((ℕ ⊕ Atom ℕ ℕ) ⊕ ℕ) ℕ),
      Lax238815Proofs.Scott.ArityOutput (ren r φ) φ₂ →
        Lax238815Proofs.Scott.ConstOutput φ₂ φ₃ →
          ∀ (A : Type) [Finite A], 1 ≤ Nat.card A →
            (DistinctModelOn O A φ₂ ↔ ModelOn O A φ₃) :=
    fun r φ₂ φ₃ h₂ h₃ => Lax238815Proofs.Scott.step5 O φ₂ (hcur2 r φ₂ h₂).1
      (h4 r φ₂ h₂) φ₃ h₃
  -- Step 4. paper: "We are left with a sentence φ without constants whose predicates have
  -- arity 1 or 2"
  have h6 : ∀ (r : ℕ → ℕ) (φ₂ : Formula (ℕ ⊕ Atom ℕ ℕ) ℕ)
      (φ₃ : Formula ((ℕ ⊕ Atom ℕ ℕ) ⊕ ℕ) ℕ),
      Lax238815Proofs.Scott.ArityOutput (ren r φ) φ₂ →
        Lax238815Proofs.Scott.ConstOutput φ₂ φ₃ →
          φ₃ ∈ (FO2 O : Set (Formula ((ℕ ⊕ Atom ℕ ℕ) ⊕ ℕ) ℕ)) ∧ φ₃.UnaryBinary :=
    fun r φ₂ φ₃ h₂ h₃ => Lax238815Proofs.Scott.step6 O φ₂ (hcur2 r φ₂ h₂)
      (h4 r φ₂ h₂) φ₃ h₃
  -- paper: "Every structure expands in exactly one way to a model of the sentences set
  -- aside, and there φ₀ is equivalent to φ, whatever the values of x and y. So the
  -- conjunction of ∀x∀y φ₀ and of the sentences set aside is a faithful output. After
  -- renaming and regrouping, it reads ∀x∀y χ ∧ ⋀_{i<m} ∀x∃y η_i with χ and η_i
  -- quantifier-free. Over domains with at least two elements, ∀x∃y η_i is equivalent to
  -- ∀x∃y (x ≠ y ∧ χ_i) for χ_i := η_i(x, x) ∨ η_i(x, y)."
  have h7 : ∀ (r : ℕ → ℕ) (φ₂ : Formula (ℕ ⊕ Atom ℕ ℕ) ℕ)
      (φ₃ : Formula ((ℕ ⊕ Atom ℕ ℕ) ⊕ ℕ) ℕ)
      (φ₄ : Formula (Name ((ℕ ⊕ Atom ℕ ℕ) ⊕ ℕ) ℕ) ℕ),
      Lax238815Proofs.Scott.ArityOutput (ren r φ) φ₂ →
        Lax238815Proofs.Scott.ConstOutput φ₂ φ₃ →
          Lax238815Proofs.Scott.QuantOutput φ₃ φ₄ →
            ∀ (A : Type) [Finite A], 2 ≤ Nat.card A →
              (ModelOn O A φ₃ ↔ ModelOn O A φ₄) :=
    fun r φ₂ φ₃ φ₄ h₂ h₃ h₄ => Lax238815Proofs.Scott.step7 O φ₃ (h6 r φ₂ φ₃ h₂ h₃).1
      (h6 r φ₂ φ₃ h₂ h₃).2 φ₄ h₄
  -- paper: "Replacing the former by the latter and adding one such conjunct with
  -- χ_m := ⊤, which rules out one-element models, yields Scott normal form."
  have h8 : ∀ (r : ℕ → ℕ) (φ₂ : Formula (ℕ ⊕ Atom ℕ ℕ) ℕ)
      (φ₃ : Formula ((ℕ ⊕ Atom ℕ ℕ) ⊕ ℕ) ℕ)
      (φ₄ : Formula (Name ((ℕ ⊕ Atom ℕ ℕ) ⊕ ℕ) ℕ) ℕ),
      Lax238815Proofs.Scott.ArityOutput (ren r φ) φ₂ →
        Lax238815Proofs.Scott.ConstOutput φ₂ φ₃ →
          Lax238815Proofs.Scott.QuantOutput φ₃ φ₄ →
            InNormalForm O φ₄ ∧
              ∀ (A : Type) [Finite A], Nat.card A = 1 → ¬ ModelOn O A φ₄ :=
    fun r φ₂ φ₃ φ₄ h₂ h₃ h₄ => Lax238815Proofs.Scott.step8 O φ₃ (h6 r φ₂ φ₃ h₂ h₃).1
      (h6 r φ₂ φ₃ h₂ h₃).2 φ₄ h₄
  -- not in the paper: the predicate names of the output are numbered, as its code needs;
  -- this keeps the models up to the names of their predicates, and Scott normal form
  have hnum : ∀ (φ₄ : Formula (Name ((ℕ ⊕ Atom ℕ ℕ) ⊕ ℕ) ℕ) ℕ)
      (f : Name ((ℕ ⊕ Atom ℕ ℕ) ⊕ ℕ) ℕ → ℕ),
      Set.InjOn f {P | ∃ n, (P, n) ∈ φ₄.preds} →
        ∀ A : Type, (ModelOn O A φ₄ ↔ ModelOn O A (number f id φ₄)) :=
    fun φ₄ f hf A => Lax238815Proofs.Scott.number_modelOn O f φ₄ hf A
  have hnumnf : ∀ (φ₄ : Formula (Name ((ℕ ⊕ Atom ℕ ℕ) ⊕ ℕ) ℕ) ℕ)
      (f : Name ((ℕ ⊕ Atom ℕ ℕ) ⊕ ℕ) ℕ → ℕ),
      InNormalForm O φ₄ → InNormalForm O (number f id φ₄) :=
    fun φ₄ f hnf => Lax238815Proofs.Scott.number_normal_form O f φ₄ hnf
  -- paper: "No step reinterprets a distinguished symbol, so all structures stay ordered."
  -- The models on both sides of every step above are ordered ones, so Steps 2 to 4,
  -- followed by the numbering of the names, are together faithful for ordered models:
  have hfaith : ∀ (r : ℕ → ℕ) (ψ : Formula ℕ ℕ),
      Lax238815Proofs.Scott.RunOutput φ r ψ →
        ∀ (A : Type) [Finite A], 2 ≤ Nat.card A →
          (DistinctModelOn O A (ren r φ) ↔ ModelOn O A ψ) := by
    intro r ψ hψ A _ hA
    obtain ⟨φ₂, φ₃, φ₄, f, h₂, h₃, h₄, hf, rfl⟩ := hψ
    have hA1 : 1 ≤ Nat.card A := le_trans (Nat.le_succ 1) hA
    exact (((h3 r φ₂ h₂ A hA1).trans (h5 r φ₂ φ₃ h₂ h₃ A hA1)).trans
      (h7 r φ₂ φ₃ φ₄ h₂ h₃ h₄ A hA)).trans (hnum φ₄ f hf A)
  -- their outputs are in Scott normal form
  have hform : ∀ (r : ℕ → ℕ) (ψ : Formula ℕ ℕ),
      Lax238815Proofs.Scott.RunOutput φ r ψ → InNormalForm O ψ := by
    intro r ψ hψ
    obtain ⟨φ₂, φ₃, φ₄, f, h₂, h₃, h₄, _, rfl⟩ := hψ
    exact hnumnf φ₄ f (h8 r φ₂ φ₃ φ₄ h₂ h₃ h₄).1
  -- and have no one-element models
  have hnoone : ∀ (r : ℕ → ℕ) (ψ : Formula ℕ ℕ),
      Lax238815Proofs.Scott.RunOutput φ r ψ →
        ∀ (A : Type) [Finite A], Nat.card A = 1 → ¬ ModelOn O A ψ := by
    intro r ψ hψ A _ hA hmod
    obtain ⟨φ₂, φ₃, φ₄, f, h₂, h₃, h₄, hf, rfl⟩ := hψ
    exact (h8 r φ₂ φ₃ φ₄ h₂ h₃ h₄).2 A hA ((hnum φ₄ f hf A).2 hmod)
  -- not in the paper: the output ∀x∀y ⊤ is in Scott normal form and has a finite ordered
  -- model
  have htriv : InNormalForm O Lax238815Proofs.Scott.trivialOutput ∧
      FinSat O Lax238815Proofs.Scott.trivialOutput :=
    Lax238815Proofs.Scott.trivial_output O
  refine ⟨fun y hy => ?_, ⟨fun hsat => ?_, fun hrun => ?_⟩⟩
  · -- every run outputs a sentence in Scott normal form and of polynomial size
    obtain ⟨ψ, hout, hcase⟩ := hruns y hy
    rcases hcase with ⟨_, hψ⟩ | ⟨r, _, hψ⟩
    · -- paper: "If it satisfies φ, the output is ∀x∀y ⊤."
      rw [hψ] at hout
      exact ⟨Lax238815Proofs.Scott.trivialOutput, hout, htriv.1, hsize0 φ⟩
    · -- paper: "Otherwise, four steps follow"
      exact ⟨ψ, hout, hform r ψ hψ, hsize φ r ψ hψ⟩
  · -- paper: "Hence φ has a finite ordered model if and only if some run outputs a sentence
    -- that does." From a model of φ to a run:
    obtain ⟨A, hfin, hne, 𝔄, hord, hmod⟩ := hsat
    by_cases hguess : Lax238815Proofs.Scott.OneModel O φ
    · -- paper: "If it satisfies φ, the output is ∀x∀y ⊤."
      obtain ⟨y, hy, hout⟩ := hone hguess
      exact ⟨y, Lax238815Proofs.Scott.trivialOutput, hy, hout, htriv.2⟩
    · -- paper: "Otherwise, four steps follow"
      have hA1 : 1 ≤ Nat.card A := Nat.card_pos
      -- not in the paper: the model has at least two elements, since φ has no one-element
      -- ordered model
      have hA : 2 ≤ Nat.card A := by
        by_contra hlt
        exact hguess ⟨A, hfin, le_antisymm (Nat.lt_succ_iff.1 (not_le.1 hlt)) hA1,
          𝔄, hord, hmod⟩
      obtain ⟨r, hr, hdist⟩ := (h2 A hA1).1 ⟨𝔄, hord, hmod⟩
      obtain ⟨y, ψ, hy, hψ, hout⟩ := hfour hguess r hr
      obtain ⟨𝔅, h𝔅⟩ := (hfaith r ψ hψ A hA).1 hdist
      exact ⟨y, ψ, hy, hout, A, hfin, hne, 𝔅, h𝔅⟩
  · -- From a run whose output has a model to a model of φ:
    obtain ⟨y, ψ, hy, hout, A, hfin, hne, 𝔅, h𝔅⟩ := hrun
    obtain ⟨ψ', hout', hcase⟩ := hruns y hy
    -- not in the paper: a word is the code of at most one sentence
    have hcode : ψ' = ψ := Lax238815Proofs.CodeFacts.code_injective (hout'.symm.trans hout)
    rcases hcase with ⟨hguess, _⟩ | ⟨r, hr, hψ'⟩
    · -- paper: "If it satisfies φ, the output is ∀x∀y ⊤." The guessed structure is a
      -- model of φ.
      obtain ⟨A₁, hfin₁, hcard₁, 𝔄₁, h𝔄₁⟩ := hguess
      have hne₁ : Nonempty A₁ := Finite.card_pos_iff.1 (hcard₁ ▸ Nat.one_pos)
      exact ⟨A₁, hfin₁, hne₁, 𝔄₁, h𝔄₁⟩
    · -- paper: "Otherwise, four steps follow"
      rw [hcode] at hψ'
      have hA1 : 1 ≤ Nat.card A := Nat.card_pos
      -- not in the paper: the model has at least two elements, since the output has no
      -- one-element models
      have hA : 2 ≤ Nat.card A :=
        Nat.lt_of_le_of_ne hA1 (fun h => hnoone r ψ hψ' A h.symm ⟨𝔅, h𝔅⟩)
      obtain ⟨𝔄, h𝔄⟩ := (h2 A hA1).2 ⟨r, hr, (hfaith r ψ hψ' A hA).2 ⟨𝔅, h𝔅⟩⟩
      exact ⟨A, hfin, hne, 𝔄, h𝔄⟩

end Lax238815Proofs
