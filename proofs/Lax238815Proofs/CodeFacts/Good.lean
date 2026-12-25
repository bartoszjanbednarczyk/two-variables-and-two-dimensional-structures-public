import Lax238815Proofs.CodeFacts.Machine

/-!
# Good formulas and the syntactic fragments

The formulas accepted by the stack machine, the good ones, are described by the notions of
the syntax: a formula is good for given options and a set of bound variables exactly if
its free variables are bound, it is free of counting quantifiers unless they are admitted,
it has no constants unless they are admitted, and its predicates have one argument, or two
if that is admitted, unless all arities are admitted. With all options on and both
variables bound, every formula is good; with no variable bound, the good formulas are
sentences.
-/

namespace Lax238815Proofs.CodeFacts

open Lax434930.PolynomialTime Lax238815.Syntax Lax238815.SentenceCodes

variable {p : Opts} {b : Bnd}

/-- The set of the bound variables. -/
def Bnd.toSet (b : Bnd) : Set Var := {v | b.has v = true}

/-- Binding a variable adds it to the set of the bound variables. -/
theorem Bnd.toSet_add (b : Bnd) (v : Var) : (b.add v).toSet = insert v b.toSet := by
  ext w
  cases v <;> cases w <;> simp [Bnd.toSet, Bnd.add, Bnd.has]

/-- With no variable bound, the set of the bound variables is empty. -/
theorem Bnd.toSet_none : Bnd.toSet (false, false) = ∅ := by
  ext w
  cases w <;> simp [Bnd.toSet, Bnd.has]

/-- With both variables bound, every variable is bound. -/
theorem Bnd.toSet_both : Bnd.toSet (true, true) = Set.univ := by
  ext w
  cases w <;> simp [Bnd.toSet, Bnd.has]

/-- A term is good exactly if its variables are bound and it is not a constant unless
constants are admitted. -/
theorem goodTerm_iff {t : Term ℕ} :
    GoodTerm p b t ↔ t.vars ⊆ b.toSet ∧ (p.cst = false → t.consts = ∅) := by
  cases t with
  | var v => simp [GoodTerm, Term.vars, Term.consts, Bnd.toSet]
  | const c => cases h : p.cst <;> simp [GoodTerm, Term.vars, Term.consts, h]

/-- The variables of an atom are in a set exactly if those of its terms are. -/
theorem atom_vars_subset {a : Atom ℕ ℕ} {s : Set Var} :
    a.vars ⊆ s ↔ ∀ t ∈ a.terms, t.vars ⊆ s :=
  ⟨fun h t ht _ hv => h ⟨t, ht, hv⟩, fun h _ ⟨t, ht, hv⟩ => h t ht hv⟩

/-- An atom has no constants exactly if its terms have none. -/
theorem atom_consts_eq_empty {a : Atom ℕ ℕ} :
    a.consts = ∅ ↔ ∀ t ∈ a.terms, t.consts = ∅ := by
  simp only [Set.eq_empty_iff_forall_notMem]
  exact ⟨fun h t ht c hc => h c ⟨t, ht, hc⟩, fun h c ⟨t, ht, hc⟩ => h t ht c hc⟩

/-- The condition on an atom of a good formula that does not concern variables: it has no
constants unless they are admitted, and if it is a predicate applied to terms, their number
is admitted. -/
def AtomOk (p : Opts) (a : Atom ℕ ℕ) : Prop :=
  (p.cst = false → a.consts = ∅) ∧
    (p.ar = false →
      ∀ P ts, a = Atom.rel P ts → ts.length = 1 ∨ (p.two = true ∧ ts.length = 2))

/-- The terms of an atom are good exactly if its variables are bound and it has no
constants unless they are admitted. -/
theorem forall_goodTerm_iff {a : Atom ℕ ℕ} :
    (∀ t ∈ a.terms, GoodTerm p b t) ↔
      a.vars ⊆ b.toSet ∧ (p.cst = false → a.consts = ∅) := by
  rw [atom_vars_subset, atom_consts_eq_empty]
  constructor
  · intro h
    exact ⟨fun t ht => (goodTerm_iff.1 (h t ht)).1,
      fun hc t ht => (goodTerm_iff.1 (h t ht)).2 hc⟩
  · intro h t ht
    exact goodTerm_iff.2 ⟨h.1 t ht, fun hc => h.2 hc t ht⟩

/-- An atom is good exactly if its variables are bound and it meets the condition on atoms
that does not concern variables. -/
theorem goodAtom_iff {a : Atom ℕ ℕ} : GoodAtom p b a ↔ a.vars ⊆ b.toSet ∧ AtomOk p a := by
  unfold AtomOk
  rw [← and_assoc, ← forall_goodTerm_iff]
  rcases a with ⟨s, t⟩ | ⟨o, s, t⟩ | ⟨P, ts⟩
  · simp [GoodAtom, Atom.terms]
  · simp [GoodAtom, Atom.terms]
  · cases h : p.ar <;> simp [GoodAtom, Atom.terms, ArityOk, h]

/-- A formula is good exactly if its free variables are bound, it is free of counting
quantifiers unless they are admitted, and its atoms meet the condition on atoms. -/
theorem good_iff_atoms {φ : Formula ℕ ℕ} :
    Good p b φ ↔ φ.freeVars ⊆ b.toSet ∧ (p.cnt = false → φ.CountingFree) ∧
      ∀ a ∈ φ.atoms, AtomOk p a := by
  induction φ generalizing b with
  | verum => simp [Good, Formula.freeVars, Formula.CountingFree, Formula.atoms]
  | atom a => simp [Good, Formula.freeVars, Formula.CountingFree, Formula.atoms, goodAtom_iff]
  | neg φ ih => simpa [Good, Formula.freeVars, Formula.CountingFree, Formula.atoms] using ih
  | and φ ψ ih₁ ih₂ =>
    simp only [Good, Formula.freeVars, Formula.CountingFree, Formula.atoms, ih₁, ih₂,
      Set.union_subset_iff, Set.mem_union, or_imp, forall_and]
    tauto
  | or φ ψ ih₁ ih₂ =>
    simp only [Good, Formula.freeVars, Formula.CountingFree, Formula.atoms, ih₁, ih₂,
      Set.union_subset_iff, Set.mem_union, or_imp, forall_and]
    tauto
  | ex v φ ih =>
    simp only [Good, Formula.freeVars, Formula.CountingFree, Formula.atoms, ih,
      Bnd.toSet_add, Set.sdiff_singleton_subset_iff]
  | all v φ ih =>
    simp only [Good, Formula.freeVars, Formula.CountingFree, Formula.atoms, ih,
      Bnd.toSet_add, Set.sdiff_singleton_subset_iff]
  | exGe n v φ ih =>
    simp only [Good, Formula.freeVars, Formula.CountingFree, Formula.atoms, ih,
      Bnd.toSet_add, Set.sdiff_singleton_subset_iff]
    cases p.cnt <;> simp

/-- A formula has no constants exactly if its atoms have none. -/
theorem consts_eq_empty_iff {φ : Formula ℕ ℕ} :
    φ.consts = ∅ ↔ ∀ a ∈ φ.atoms, a.consts = ∅ := by
  simp only [Set.eq_empty_iff_forall_notMem]
  exact ⟨fun h a ha c hc => h c ⟨a, ha, hc⟩, fun h c ⟨a, ha, hc⟩ => h a ha c hc⟩

/-- A condition on arities holds for the predicates of a formula exactly if it holds for
the numbers of terms of its atoms that are predicates applied to terms. -/
theorem forall_preds_iff {φ : Formula ℕ ℕ} {C : ℕ → Prop} :
    (∀ q ∈ φ.preds, C q.2) ↔
      ∀ a ∈ φ.atoms, ∀ P ts, a = Atom.rel P ts → C ts.length := by
  constructor
  · rintro h a ha P ts rfl
    exact h (P, ts.length) ⟨ts, ha, rfl⟩
  · rintro h ⟨P, n⟩ ⟨ts, ha, rfl⟩
    exact h _ ha P ts rfl

/-- The atoms of a formula meet the condition on atoms exactly if the formula has no
constants unless they are admitted and its predicates have an admitted arity. -/
theorem forall_atomOk_iff {φ : Formula ℕ ℕ} :
    (∀ a ∈ φ.atoms, AtomOk p a) ↔ (p.cst = false → φ.consts = ∅) ∧
      (p.ar = false → ∀ q ∈ φ.preds, q.2 = 1 ∨ (p.two = true ∧ q.2 = 2)) := by
  rw [consts_eq_empty_iff, forall_preds_iff (C := fun n => n = 1 ∨ (p.two = true ∧ n = 2))]
  unfold AtomOk
  constructor
  · intro h
    exact ⟨fun hc a ha => (h a ha).1 hc, fun hr a ha => (h a ha).2 hr⟩
  · intro h a ha
    exact ⟨fun hc => h.1 hc a ha, fun hr => h.2 hr a ha⟩

/-- A formula is good exactly if its free variables are bound, it is free of counting
quantifiers unless they are admitted, it has no constants unless they are admitted, and its
predicates have one argument, or two if that is admitted, unless all arities are
admitted. -/
theorem good_iff {φ : Formula ℕ ℕ} :
    Good p b φ ↔ φ.freeVars ⊆ b.toSet ∧ (p.cnt = false → φ.CountingFree) ∧
      (p.cst = false → φ.consts = ∅) ∧
      (p.ar = false → ∀ q ∈ φ.preds, q.2 = 1 ∨ (p.two = true ∧ q.2 = 2)) := by
  rw [good_iff_atoms, forall_atomOk_iff]

/-- With all options on and both variables bound, every formula is good. -/
theorem good_all (φ : Formula ℕ ℕ) : Good ⟨true, true, true, true⟩ (true, true) φ := by
  simp [good_iff, Bnd.toSet_both]

/-- With all options on and no variable bound, the good formulas are the sentences. -/
theorem good_sentence_iff {φ : Formula ℕ ℕ} :
    Good ⟨true, true, true, true⟩ (false, false) φ ↔ φ.IsSentence := by
  simp [good_iff, Bnd.toSet_none, Formula.IsSentence]

/-- Without counting quantifiers and no variable bound, the good formulas are the sentences
without counting quantifiers. -/
theorem good_countingFree_iff {φ : Formula ℕ ℕ} :
    Good ⟨false, true, true, true⟩ (false, false) φ ↔ φ.IsSentence ∧ φ.CountingFree := by
  simp [good_iff, Bnd.toSet_none, Formula.IsSentence]

/-- With no variable bound, constants not admitted and predicates with one or two
arguments, the good formulas are the sentences without constants whose predicates are unary
or binary, free of counting quantifiers unless these are admitted. -/
theorem good_unaryBinary_iff {c : Bool} {φ : Formula ℕ ℕ} :
    Good ⟨c, false, false, true⟩ (false, false) φ ↔
      φ.IsSentence ∧ (c = false → φ.CountingFree) ∧ φ.UnaryBinary := by
  simp [good_iff, Bnd.toSet_none, Formula.IsSentence, Formula.UnaryBinary]

/-- With no variable bound, constants not admitted and predicates with one argument, the
good formulas are the sentences without constants whose predicates are unary, free of
counting quantifiers unless these are admitted. -/
theorem good_unaryAuxiliary_iff {c : Bool} {φ : Formula ℕ ℕ} :
    Good ⟨c, false, false, false⟩ (false, false) φ ↔
      φ.IsSentence ∧ (c = false → φ.CountingFree) ∧ φ.UnaryAuxiliary := by
  simp [good_iff, Bnd.toSet_none, Formula.IsSentence, Formula.UnaryAuxiliary]

end Lax238815Proofs.CodeFacts
