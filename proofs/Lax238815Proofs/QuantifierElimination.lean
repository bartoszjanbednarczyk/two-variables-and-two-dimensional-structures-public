import Mathlib.Tactic
import Lax238815.QuantifierElimination
import Lax238815Proofs.FormulaFacts

set_option linter.unusedVariables.analyzeTactics true

/-!
# Eliminating nested quantifiers

Step 4 of the reduction to Scott normal form (Appendix A). With `∀` read as `¬∃¬`, a
subformula `θ = ∃v η` with `η` quantifier-free is replaced by `P_θ(u)` for a fresh unary
predicate `P_θ`, and the sentence `∀u (P_θ(u) ↔ θ)` is set aside, until the quantifier-free
formula `φ₀` is left. The paper's argument is two sentences: every structure expands in
exactly one way to a model of the sentences set aside, and there `φ₀` is equivalent to `φ`,
whatever the values of `x` and `y`; so the conjunction of `∀x∀y φ₀` and of the sentences set
aside is a faithful output. The paper states the other statements of the passage without
proof.
-/

namespace Lax238815Proofs

open Lax238815.Syntax Lax238815.Semantics Lax238815.OrderedStructures
open Lax238815.FaithfulSteps Lax238815.QuantifierElimination
open Lax238815.ConstantElimination (Elim Added ElimAtom replAtom replTerm mark someMark oneMark
  apartMarks)

/-- The atom has a distinguished symbol of `O`, or a predicate with one or two arguments, or
is an equality. -/
abbrev QuantifierElimination.GoodAtom {ν κ : Type} (O : Set OrdSym) (γ : Atom ν κ) : Prop :=
  (∀ o s t, γ = Atom.ord o s t → o ∈ O) ∧
    ∀ P ts, γ = Atom.rel P ts → ts.length = 1 ∨ ts.length = 2

/-- Replacing a constant by the variable `u` in a term adds at most the variable `u`. -/
theorem QuantifierElimination.replTerm_vars {κ : Type} [DecidableEq κ] (c : κ) (u : Var)
    (t : Term κ) : (replTerm c u t).vars ⊆ t.vars ∪ {u} := by
  cases t with
  | var v => exact Set.subset_union_left
  | const d =>
    show (if d = c then Term.var u else Term.const d).vars ⊆ _
    split_ifs
    · exact Set.subset_union_right
    · exact Set.subset_union_left

/-- Replacing a constant by the variable `u` in an atom adds at most the variable `u`. -/
theorem QuantifierElimination.replAtom_vars {ν κ : Type} [DecidableEq κ] (c : κ) (u : Var)
    (γ : Atom ν κ) : (replAtom c u γ).vars ⊆ γ.vars ∪ {u} := by
  have hterms : (replAtom c u γ).terms = γ.terms.map (replTerm c u) := by
    cases γ <;> rfl
  rintro w ⟨t', ht', hw⟩
  rw [hterms, List.mem_map] at ht'
  obtain ⟨t, ht, rfl⟩ := ht'
  rcases QuantifierElimination.replTerm_vars c u t hw with h | h
  · exact Or.inl ⟨t, ht, h⟩
  · exact Or.inr h

/-- Replacing a constant by a variable keeps the symbol of an atom and the number of its
arguments. -/
theorem QuantifierElimination.replAtom_good {ν κ : Type} [DecidableEq κ] (O : Set OrdSym)
    (c : κ) (u : Var) (γ : Atom ν κ) (h : QuantifierElimination.GoodAtom O γ) :
    QuantifierElimination.GoodAtom O (replAtom c u γ) := by
  cases γ with
  | eq s t => exact ⟨fun o s' t' he => (by cases he), fun P ts he => by cases he⟩
  | ord o s t =>
    refine ⟨fun o' s' t' he => ?_, fun P ts he => by cases he⟩
    cases he
    exact h.1 o s t rfl
  | rel P ts =>
    refine ⟨fun o' s' t' he => (by cases he), fun P' ts' he => ?_⟩
    cases he
    rw [List.length_map]
    exact h.2 P ts rfl

/-- An atom of the input has the same variables in the output of Step 3. -/
theorem QuantifierElimination.oldAtom_vars {ν κ : Type} (γ : Atom ν κ) :
    (Lax238815.ConstantElimination.oldAtom γ).vars = γ.vars := by
  cases γ <;> rfl

/-- An atom of the input has the same constants in the output of Step 3. -/
theorem QuantifierElimination.oldAtom_consts {ν κ : Type} (γ : Atom ν κ) :
    (Lax238815.ConstantElimination.oldAtom γ).consts = γ.consts := by
  cases γ <;> rfl

/-- An atom of the input keeps its symbol and the number of its arguments in the output of
Step 3. -/
theorem QuantifierElimination.oldAtom_good {ν κ : Type} (O : Set OrdSym) (γ : Atom ν κ)
    (h : QuantifierElimination.GoodAtom O γ) :
    QuantifierElimination.GoodAtom O (Lax238815.ConstantElimination.oldAtom γ) := by
  cases γ with
  | eq s t => exact ⟨fun o s' t' he => (by cases he), fun P ts he => by cases he⟩
  | ord o s t =>
    refine ⟨fun o' s' t' he => ?_, fun P ts he => by cases he⟩
    cases he
    exact h.1 o s t rfl
  | rel P ts =>
    refine ⟨fun o' s' t' he => (by cases he), fun P' ts' he => ?_⟩
    cases he
    exact h.2 P ts rfl

/-- The only variable of the atom `P_c(u)` is `u`. -/
theorem QuantifierElimination.mark_freeVars {ν κ : Type} (c : κ) (u : Var) :
    (mark c u : Formula (ν ⊕ κ) κ).freeVars ⊆ {u} := by
  rintro w ⟨t, ht, hw⟩
  rw [show (Atom.rel (Sum.inr c) [Term.var u] : Atom (ν ⊕ κ) κ).terms = [Term.var u] from rfl,
    List.mem_singleton] at ht
  rw [ht] at hw
  exact hw

/-- The atom `P_c(u)` has a unary predicate and no constant. -/
theorem QuantifierElimination.mark_atoms {ν κ : Type} (O : Set OrdSym) (c : κ) (u : Var) :
    ∀ γ' ∈ (mark c u : Formula (ν ⊕ κ) κ).atoms,
      QuantifierElimination.GoodAtom O γ' ∧ γ'.consts = ∅ := by
  intro γ' hγ'
  have h : γ' = Atom.rel (Sum.inr c) [Term.var u] := hγ'
  rw [h]
  refine ⟨⟨fun o s t he => (by cases he), fun P ts he => ?_⟩, ?_⟩
  · cases he
    exact Or.inl rfl
  · apply Set.eq_empty_of_forall_notMem
    rintro d ⟨t, ht, hd⟩
    rw [show (Atom.rel (Sum.inr c) [Term.var u] : Atom (ν ⊕ κ) κ).terms = [Term.var u] from rfl,
      List.mem_singleton] at ht
    rw [ht] at hd
    exact hd

/-- Eliminating the constants from an atom adds no free variable and no counting quantifier,
and leaves atoms without constants, with the old distinguished symbols and with one or two
arguments. -/
theorem QuantifierElimination.elimAtom_spec {ν κ : Type} [DecidableEq κ] (O : Set OrdSym)
    {γ : Atom ν κ} {ψ : Formula (ν ⊕ κ) κ} (h : ElimAtom γ ψ)
    (hγ : QuantifierElimination.GoodAtom O γ) :
    ψ.freeVars ⊆ γ.vars ∧
      (∀ γ' ∈ ψ.atoms, QuantifierElimination.GoodAtom O γ' ∧ γ'.consts = ∅) ∧
      ψ.CountingFree := by
  induction h with
  | done γ hc =>
    refine ⟨(QuantifierElimination.oldAtom_vars γ).subset, ?_, trivial⟩
    intro γ' hγ'
    have h : γ' = Lax238815.ConstantElimination.oldAtom γ := hγ'
    rw [h]
    exact ⟨QuantifierElimination.oldAtom_good O γ hγ,
      (QuantifierElimination.oldAtom_consts γ).trans hc⟩
  | step γ c u ψ _ _ _ ih =>
    obtain ⟨hfv, hat, hcf⟩ := ih (QuantifierElimination.replAtom_good O c u γ hγ)
    refine ⟨?_, ?_, ⟨trivial, hcf⟩⟩
    · rintro w ⟨hw | hw, hwu⟩
      · exact absurd (QuantifierElimination.mark_freeVars c u hw) hwu
      · rcases QuantifierElimination.replAtom_vars c u γ (hfv hw) with h | h
        · exact h
        · exact absurd h hwu
    · rintro γ' (hγ' | hγ')
      · exact QuantifierElimination.mark_atoms O c u γ' hγ'
      · exact hat γ' hγ'

/-- Eliminating the constants from every atom of a formula adds no free variable and no
counting quantifier, and leaves atoms without constants, with the old distinguished symbols
and with one or two arguments. -/
theorem QuantifierElimination.elim_spec {ν κ : Type} [DecidableEq κ] (O : Set OrdSym)
    {φ : Formula ν κ} {φ' : Formula (ν ⊕ κ) κ} (h : Elim φ φ')
    (hφ : ∀ γ ∈ φ.atoms, QuantifierElimination.GoodAtom O γ) :
    φ'.freeVars ⊆ φ.freeVars ∧
      (∀ γ' ∈ φ'.atoms, QuantifierElimination.GoodAtom O γ' ∧ γ'.consts = ∅) ∧
      (φ.CountingFree → φ'.CountingFree) := by
  induction h with
  | verum =>
    exact ⟨subset_rfl, fun γ' hγ' => absurd hγ' (Set.notMem_empty γ'), fun h => h⟩
  | atom γ ψ h =>
    obtain ⟨h1, h2, h3⟩ := QuantifierElimination.elimAtom_spec O h (hφ γ rfl)
    exact ⟨h1, h2, fun _ => h3⟩
  | neg _ _ _ ih => exact ih hφ
  | and φ ψ φ' ψ' _ _ ih₁ ih₂ =>
    obtain ⟨a1, a2, a3⟩ := ih₁ (fun γ hγ => hφ γ (Or.inl hγ))
    obtain ⟨b1, b2, b3⟩ := ih₂ (fun γ hγ => hφ γ (Or.inr hγ))
    exact ⟨Set.union_subset_union a1 b1, fun γ' hγ' => hγ'.elim (a2 γ') (b2 γ'),
      fun h => ⟨a3 h.1, b3 h.2⟩⟩
  | or φ ψ φ' ψ' _ _ ih₁ ih₂ =>
    obtain ⟨a1, a2, a3⟩ := ih₁ (fun γ hγ => hφ γ (Or.inl hγ))
    obtain ⟨b1, b2, b3⟩ := ih₂ (fun γ hγ => hφ γ (Or.inr hγ))
    exact ⟨Set.union_subset_union a1 b1, fun γ' hγ' => hγ'.elim (a2 γ') (b2 γ'),
      fun h => ⟨a3 h.1, b3 h.2⟩⟩
  | ex v φ φ' _ ih =>
    obtain ⟨a1, a2, a3⟩ := ih hφ
    exact ⟨Set.sdiff_subset_sdiff_left a1, a2, a3⟩
  | all v φ φ' _ ih =>
    obtain ⟨a1, a2, a3⟩ := ih hφ
    exact ⟨Set.sdiff_subset_sdiff_left a1, a2, a3⟩
  | exGe n v φ φ' _ ih =>
    obtain ⟨a1, a2, _⟩ := ih hφ
    exact ⟨Set.sdiff_subset_sdiff_left a1, a2, fun h => h.elim⟩

/-- A formula without free variables whose atoms have no constants, distinguished symbols
of `O` and one or two arguments is a sentence of `C²[O]` without constants whose predicates
have arity `1` or `2`. -/
theorem QuantifierElimination.good_sentence {ν κ : Type} (O : Set OrdSym) (σ : Formula ν κ)
    (hfv : σ.freeVars ⊆ ∅)
    (hat : ∀ γ' ∈ σ.atoms, QuantifierElimination.GoodAtom O γ' ∧ γ'.consts = ∅) :
    σ ∈ (C2 O : Set (Formula ν κ)) ∧ σ.UnaryBinary := by
  refine ⟨⟨Set.subset_empty_iff.mp hfv, ?_⟩, ?_, ?_⟩
  · rintro o ⟨s, t, h⟩
    exact (hat _ h).1.1 o s t rfl
  · apply Set.eq_empty_of_forall_notMem
    rintro c ⟨a, ha, hc⟩
    rw [(hat a ha).2] at hc
    exact hc
  · rintro p ⟨ts, h, hl⟩
    rw [← hl]
    exact (hat _ h).1.2 p.1 ts rfl

/-- The conjuncts added at the end of Step 3 have no free variables, no counting quantifiers
and no constants, and their predicates are unary. -/
theorem QuantifierElimination.added_spec {ν κ : Type} (O : Set OrdSym) (φ : Formula ν κ)
    (σ : Formula (ν ⊕ κ) κ) (hσ : σ ∈ Added φ) :
    σ.freeVars ⊆ ∅ ∧
      (∀ γ' ∈ σ.atoms, QuantifierElimination.GoodAtom O γ' ∧ γ'.consts = ∅) ∧
      σ.CountingFree := by
  have heq : ∀ γ' ∈ (Formula.eq Term.x Term.y : Formula (ν ⊕ κ) κ).atoms,
      QuantifierElimination.GoodAtom O γ' ∧ γ'.consts = ∅ := by
    intro γ' hγ'
    have h : γ' = Atom.eq Term.x Term.y := hγ'
    rw [h]
    refine ⟨⟨fun o s t he => (by cases he), fun P ts he => by cases he⟩, ?_⟩
    apply Set.eq_empty_of_forall_notMem
    rintro d ⟨t, ht, hd⟩
    have ht' : t = Term.x ∨ t = Term.y := by simpa [Atom.terms] using ht
    rcases ht' with rfl | rfl <;> exact hd
  have heqfv : (Formula.eq Term.x Term.y : Formula (ν ⊕ κ) κ).freeVars ⊆ {Var.x, Var.y} := by
    intro w _
    cases w
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases hσ with ⟨c, _, rfl | rfl⟩ | ⟨c, _, d, _, _, rfl⟩
  · refine ⟨?_, QuantifierElimination.mark_atoms O c .x, trivial⟩
    rintro w ⟨hw, hwx⟩
    exact absurd (QuantifierElimination.mark_freeVars c .x hw) hwx
  · refine ⟨?_, ?_, ⟨⟨trivial, trivial⟩, trivial⟩⟩
    · rintro w ⟨⟨(hw | hw) | hw, hwy⟩, hwx⟩
      · exact absurd (QuantifierElimination.mark_freeVars c .x hw) hwx
      · exact absurd (QuantifierElimination.mark_freeVars c .y hw) hwy
      · rcases heqfv hw with h | h
        · exact absurd h hwx
        · exact absurd h hwy
    · rintro γ' ((hγ' | hγ') | hγ')
      · exact QuantifierElimination.mark_atoms O c .x γ' hγ'
      · exact QuantifierElimination.mark_atoms O c .y γ' hγ'
      · exact heq γ' hγ'
  · refine ⟨?_, ?_, ⟨trivial, trivial⟩⟩
    · rintro w ⟨hw | hw, hwx⟩
      · exact absurd (QuantifierElimination.mark_freeVars c .x hw) hwx
      · exact absurd (QuantifierElimination.mark_freeVars d .x hw) hwx
    · rintro γ' (hγ' | hγ')
      · exact QuantifierElimination.mark_atoms O c .x γ' hγ'
      · exact QuantifierElimination.mark_atoms O d .x γ' hγ'

/-- Paper: "We are left with a sentence φ without constants whose predicates have arity 1
or 2 [Pratt-Hartmann, Lems. 3.1 and 3.3]."

The conjuncts of the output of Step 3 are sentences over the same distinguished symbols,
without constants, with predicates of arity `1` or `2`, and without counting quantifiers if
the input has none.

Paper uses: none -/
theorem QuantifierElimination.step1 {ν κ : Type} [DecidableEq κ] (O : Set OrdSym)
    (φ : Formula ν κ) (hφ : φ ∈ (C2 O : Set (Formula ν κ)))
    (har : ∀ p ∈ φ.preds, p.2 = 1 ∨ p.2 = 2)
    (φ' : Formula (ν ⊕ κ) κ) (helim : Elim φ φ')
    (σ : Formula (ν ⊕ κ) κ) (hσ : σ = φ' ∨ σ ∈ Added φ) :
    σ ∈ (C2 O : Set (Formula (ν ⊕ κ) κ)) ∧ σ.UnaryBinary ∧
      (φ.CountingFree → σ.CountingFree) := by
  have hgood : ∀ γ ∈ φ.atoms, QuantifierElimination.GoodAtom O γ := fun γ hγ =>
    ⟨fun o s t he => hφ.2 ⟨s, t, he ▸ hγ⟩,
      fun P ts he => har (P, ts.length) ⟨ts, he ▸ hγ, rfl⟩⟩
  rcases hσ with rfl | hσ
  · obtain ⟨h1, h2, h3⟩ := QuantifierElimination.elim_spec O helim hgood
    have hsent : φ.freeVars = ∅ := hφ.1
    have h := QuantifierElimination.good_sentence O σ (hsent ▸ h1) h2
    exact ⟨h.1, h.2, h3⟩
  · obtain ⟨h1, h2, h3⟩ := QuantifierElimination.added_spec O φ σ hσ
    have h := QuantifierElimination.good_sentence O σ h1 h2
    exact ⟨h.1, h.2, fun _ => h3⟩

/--
---
conclusion: Lax238815.QuantifierElimination.left_with
---
The paper states this without proof, with a pointer to the book it follows.
The evident argument: it is read off the construction of Step 3.
-/
theorem QuantifierElimination.left_with {ν κ : Type} [DecidableEq κ] (O : Set OrdSym)
    (φ : Formula ν κ) (hφ : φ ∈ (C2 O : Set (Formula ν κ)))
    (har : ∀ p ∈ φ.preds, p.2 = 1 ∨ p.2 = 2)
    (φ' : Formula (ν ⊕ κ) κ) (helim : Lax238815.ConstantElimination.Elim φ φ')
    (σ : Formula (ν ⊕ κ) κ) (hσ : σ = φ' ∨ σ ∈ Lax238815.ConstantElimination.Added φ) :
    σ ∈ (C2 O : Set (Formula (ν ⊕ κ) κ)) ∧ σ.UnaryBinary ∧
      (φ.CountingFree → σ.CountingFree) := by
  -- paper: "We are left with a sentence φ without constants whose predicates have arity 1
  -- or 2 [Pratt-Hartmann, Lems. 3.1 and 3.3]."
  have h := Lax238815Proofs.QuantifierElimination.step1 O φ hφ har φ' helim σ hσ
  exact h

/-- The variable other than `v` is not `v`. -/
theorem QuantifierElimination.other_ne (v : Var) : other v ≠ v := by
  cases v <;> simp [other]

/-- The atom `P_θ(u)` holds under an assignment if and only if `P_θ` holds for the value
of `u`. -/
theorem QuantifierElimination.sat_fresh {ν κ A : Type} (𝔄' : Struct (Name ν κ) κ A)
    (g : Var → A) (v : Var) (η : Formula (Name ν κ) κ) :
    𝔄'.Sat g (fresh v η) ↔ 𝔄'.rel (.sub (.ex v η)) [g (other v)] :=
  Iff.rfl

/-- Giving `u` the value `a` and then `v` a value leaves `u` with the value `a`. -/
theorem QuantifierElimination.update_other {A : Type} (g : Var → A) (v : Var) (a b : A) :
    Function.update (Function.update g (other v) a) v b (other v) = a := by
  rw [Function.update_of_ne (QuantifierElimination.other_ne v), Function.update_self]

/-- Paper: "As long as φ contains a quantifier, we choose a subformula θ = ∃v η with η
quantifier-free, let u be the variable other than v, replace θ by P_θ(u) for a fresh unary
predicate P_θ, and set aside ∀u (P_θ(u) ↔ θ), i.e.
∀u∀v (η → P_θ(u)) ∧ ∀u∃v (P_θ(u) → η)."

The sentence asserts that the two forms of the sentence set aside say the same: a structure
with a non-empty domain is a model of `∀u (P_θ(u) ↔ θ)` if and only if it is a model of the
displayed conjunction. The rest of the sentence describes the replacements.

Paper uses: none -/
theorem QuantifierElimination.step2 {ν κ A : Type} [Nonempty A]
    (𝔄' : Struct (Name ν κ) κ A) (p : Var × Formula (Name ν κ) κ) :
    𝔄'.Models (asideIff p) ↔ 𝔄'.Models (aside p) := by
  obtain ⟨v, η⟩ := p
  have key : ∀ (g : Var → A) (a b : A),
      Function.update (Function.update g (other v) a) v b (other v) = a :=
    fun g a b => QuantifierElimination.update_other g v a b
  constructor
  · intro h
    have h' : ∀ (g : Var → A) (a : A),
        (¬ 𝔄'.rel (.sub (.ex v η)) [a] ∨
          ∃ b, 𝔄'.Sat (Function.update (Function.update g (other v) a) v b) η) ∧
        (¬ (∃ b, 𝔄'.Sat (Function.update (Function.update g (other v) a) v b) η) ∨
          𝔄'.rel (.sub (.ex v η)) [a]) := by
      intro g a
      have := h g a
      simpa [Formula.iff, Formula.imp, Struct.Sat, QuantifierElimination.sat_fresh] using this
    intro g
    refine ⟨fun a b => ?_, fun a => ?_⟩
    · show ¬ 𝔄'.Sat (Function.update (Function.update g (other v) a) v b) η ∨
        𝔄'.rel (.sub (.ex v η)) [Function.update (Function.update g (other v) a) v b (other v)]
      rw [key]
      by_cases hs : 𝔄'.Sat (Function.update (Function.update g (other v) a) v b) η
      · exact Or.inr ((h' g a).2.resolve_left (fun hn => hn ⟨b, hs⟩))
      · exact Or.inl hs
    · show ∃ b, ¬ 𝔄'.rel (.sub (.ex v η))
          [Function.update (Function.update g (other v) a) v b (other v)] ∨
        𝔄'.Sat (Function.update (Function.update g (other v) a) v b) η
      by_cases hp : 𝔄'.rel (.sub (.ex v η)) [a]
      · obtain ⟨b, hb⟩ := (h' g a).1.resolve_left (fun hn => hn hp)
        exact ⟨b, Or.inr hb⟩
      · obtain ⟨b⟩ := ‹Nonempty A›
        exact ⟨b, Or.inl (by rw [key]; exact hp)⟩
  · intro h g a
    obtain ⟨h1, h2⟩ := h g
    have h1' : ∀ b, ¬ 𝔄'.Sat (Function.update (Function.update g (other v) a) v b) η ∨
        𝔄'.rel (.sub (.ex v η)) [a] := by
      intro b
      have hb : ¬ 𝔄'.Sat (Function.update (Function.update g (other v) a) v b) η ∨
          𝔄'.rel (.sub (.ex v η))
            [Function.update (Function.update g (other v) a) v b (other v)] := h1 a b
      rw [key] at hb
      exact hb
    have h2' : ∃ b, ¬ 𝔄'.rel (.sub (.ex v η)) [a] ∨
        𝔄'.Sat (Function.update (Function.update g (other v) a) v b) η := by
      obtain ⟨b, hb⟩ := h2 a
      have hb' : ¬ 𝔄'.rel (.sub (.ex v η))
            [Function.update (Function.update g (other v) a) v b (other v)] ∨
          𝔄'.Sat (Function.update (Function.update g (other v) a) v b) η := hb
      rw [key] at hb'
      exact ⟨b, hb'⟩
    show (¬ 𝔄'.rel (.sub (.ex v η)) [Function.update g (other v) a (other v)] ∨
          ∃ b, 𝔄'.Sat (Function.update (Function.update g (other v) a) v b) η) ∧
        (¬ (∃ b, 𝔄'.Sat (Function.update (Function.update g (other v) a) v b) η) ∨
          𝔄'.rel (.sub (.ex v η)) [Function.update g (other v) a (other v)])
    rw [Function.update_self]
    constructor
    · by_cases hp : 𝔄'.rel (.sub (.ex v η)) [a]
      · obtain ⟨b, hb⟩ := h2'
        exact Or.inr ⟨b, hb.resolve_left (fun hn => hn hp)⟩
      · exact Or.inl hp
    · by_cases hs : ∃ b, 𝔄'.Sat (Function.update (Function.update g (other v) a) v b) η
      · obtain ⟨b, hb⟩ := hs
        exact Or.inr ((h1' b).resolve_left (fun hn => hn hb))
      · exact Or.inl hs

/--
---
conclusion: Lax238815.QuantifierElimination.aside_iff
---
The paper gives the two forms of the sentence set aside side by side, joined by "i.e.".
The paper states this without proof.
-/
theorem QuantifierElimination.aside_iff {ν κ A : Type} [Finite A] [Nonempty A]
    (𝔄' : Struct (Name ν κ) κ A) (p : Var × Formula (Name ν κ) κ) :
    𝔄'.Models (asideIff p) ↔ 𝔄'.Models (aside p) := by
  -- paper: "As long as φ contains a quantifier, we choose a subformula θ = ∃v η with η
  -- quantifier-free, let u be the variable other than v, replace θ by P_θ(u) for a fresh
  -- unary predicate P_θ, and set aside ∀u (P_θ(u) ↔ θ), i.e.
  -- ∀u∀v (η → P_θ(u)) ∧ ∀u∃v (P_θ(u) → η)."
  have h := Lax238815Proofs.QuantifierElimination.step2 𝔄' p
  exact h

/-- The number of quantifiers of a formula. -/
def QuantifierElimination.quantifiers {ν κ : Type} : Formula ν κ → ℕ
  | .verum => 0
  | .atom _ => 0
  | .neg φ => QuantifierElimination.quantifiers φ
  | .and φ ψ => QuantifierElimination.quantifiers φ + QuantifierElimination.quantifiers ψ
  | .or φ ψ => QuantifierElimination.quantifiers φ + QuantifierElimination.quantifiers ψ
  | .ex _ φ => QuantifierElimination.quantifiers φ + 1
  | .all _ φ => QuantifierElimination.quantifiers φ + 1
  | .exGe _ _ φ => QuantifierElimination.quantifiers φ + 1

/-- The only quantifier of the formula is `∃`. -/
def QuantifierElimination.OnlyEx {ν κ : Type} : Formula ν κ → Prop
  | .verum => True
  | .atom _ => True
  | .neg φ => QuantifierElimination.OnlyEx φ
  | .and φ ψ => QuantifierElimination.OnlyEx φ ∧ QuantifierElimination.OnlyEx ψ
  | .or φ ψ => QuantifierElimination.OnlyEx φ ∧ QuantifierElimination.OnlyEx ψ
  | .ex _ φ => QuantifierElimination.OnlyEx φ
  | .all _ _ => False
  | .exGe _ _ _ => False

/-- With `∀` read as `¬∃¬`, a formula without counting quantifiers has `∃` as its only
quantifier. -/
theorem QuantifierElimination.onlyEx_start {ν κ : Type} (φ : Formula ν κ)
    (h : φ.CountingFree) : QuantifierElimination.OnlyEx (start φ) := by
  induction φ with
  | verum => trivial
  | atom a => trivial
  | neg φ ih => exact ih h
  | and φ ψ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | or φ ψ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | ex v φ ih => exact ih h
  | all v φ ih => exact ih h
  | exGe _ _ _ _ => exact h.elim

/-- A quantifier-free formula has no quantifiers. -/
theorem QuantifierElimination.quantifiers_qf {ν κ : Type} (ψ : Formula ν κ)
    (h : ψ.QuantifierFree) : QuantifierElimination.quantifiers ψ = 0 := by
  induction ψ with
  | verum => rfl
  | atom a => rfl
  | neg φ ih => exact ih h
  | and φ ψ ih₁ ih₂ =>
    show QuantifierElimination.quantifiers φ + QuantifierElimination.quantifiers ψ = 0
    rw [ih₁ h.1, ih₂ h.2]
  | or φ ψ ih₁ ih₂ =>
    show QuantifierElimination.quantifiers φ + QuantifierElimination.quantifiers ψ = 0
    rw [ih₁ h.1, ih₂ h.2]
  | ex _ _ _ => exact h.elim
  | all _ _ _ => exact h.elim
  | exGe _ _ _ _ => exact h.elim

/-- A formula whose only quantifier is `∃` is quantifier-free, or it has a subformula
`∃v η` with `η` quantifier-free, and replacing it by `P_θ(u)` removes one quantifier. -/
theorem QuantifierElimination.choose_subformula {ν κ : Type} (ψ : Formula (Name ν κ) κ)
    (h : QuantifierElimination.OnlyEx ψ) :
    ψ.QuantifierFree ∨ ∃ (v : Var) (η ψ' : Formula (Name ν κ) κ), η.QuantifierFree ∧
      Replace (.ex v η) (fresh v η) ψ ψ' ∧ QuantifierElimination.OnlyEx ψ' ∧
      QuantifierElimination.quantifiers ψ' + 1 = QuantifierElimination.quantifiers ψ := by
  induction ψ with
  | verum => exact Or.inl trivial
  | atom a => exact Or.inl trivial
  | neg φ ih =>
    rcases ih h with hq | ⟨v, η, φ', hη, hrep, ho, hc⟩
    · exact Or.inl hq
    · exact Or.inr ⟨v, η, .neg φ', hη, Replace.neg φ φ' hrep, ho, hc⟩
  | and φ ψ ih₁ ih₂ =>
    rcases ih₁ h.1 with hq₁ | ⟨v, η, φ', hη, hrep, ho, hc⟩
    · rcases ih₂ h.2 with hq₂ | ⟨v, η, ψ', hη, hrep, ho, hc⟩
      · exact Or.inl ⟨hq₁, hq₂⟩
      · refine Or.inr ⟨v, η, .and φ ψ', hη, Replace.andRight ψ ψ' φ hrep, ⟨h.1, ho⟩, ?_⟩
        show QuantifierElimination.quantifiers φ + QuantifierElimination.quantifiers ψ' + 1 =
          QuantifierElimination.quantifiers φ + QuantifierElimination.quantifiers ψ
        omega
    · refine Or.inr ⟨v, η, .and φ' ψ, hη, Replace.andLeft φ φ' ψ hrep, ⟨ho, h.2⟩, ?_⟩
      show QuantifierElimination.quantifiers φ' + QuantifierElimination.quantifiers ψ + 1 =
        QuantifierElimination.quantifiers φ + QuantifierElimination.quantifiers ψ
      omega
  | or φ ψ ih₁ ih₂ =>
    rcases ih₁ h.1 with hq₁ | ⟨v, η, φ', hη, hrep, ho, hc⟩
    · rcases ih₂ h.2 with hq₂ | ⟨v, η, ψ', hη, hrep, ho, hc⟩
      · exact Or.inl ⟨hq₁, hq₂⟩
      · refine Or.inr ⟨v, η, .or φ ψ', hη, Replace.orRight ψ ψ' φ hrep, ⟨h.1, ho⟩, ?_⟩
        show QuantifierElimination.quantifiers φ + QuantifierElimination.quantifiers ψ' + 1 =
          QuantifierElimination.quantifiers φ + QuantifierElimination.quantifiers ψ
        omega
    · refine Or.inr ⟨v, η, .or φ' ψ, hη, Replace.orLeft φ φ' ψ hrep, ⟨ho, h.2⟩, ?_⟩
      show QuantifierElimination.quantifiers φ' + QuantifierElimination.quantifiers ψ + 1 =
        QuantifierElimination.quantifiers φ + QuantifierElimination.quantifiers ψ
      omega
  | ex v φ ih =>
    rcases ih h with hq | ⟨w, η, φ', hη, hrep, ho, hc⟩
    · refine Or.inr ⟨v, φ, fresh v φ, hq, Replace.here, trivial, ?_⟩
      show 0 + 1 = QuantifierElimination.quantifiers φ + 1
      rw [QuantifierElimination.quantifiers_qf φ hq]
    · refine Or.inr ⟨w, η, .ex v φ', hη, Replace.ex v φ φ' hrep, ho, ?_⟩
      show QuantifierElimination.quantifiers φ' + 1 + 1 =
        QuantifierElimination.quantifiers φ + 1
      omega
  | all _ _ _ => exact h.elim
  | exGe _ _ _ _ => exact h.elim

/-- By induction on the number of quantifiers: from a formula whose only quantifier is `∃`,
the replacements can be carried out until no quantifier is left. -/
theorem QuantifierElimination.run_exists {ν κ : Type} (n : ℕ) :
    ∀ ψ : Formula (Name ν κ) κ, QuantifierElimination.OnlyEx ψ →
      QuantifierElimination.quantifiers ψ = n →
      ∃ (φ₀ : Formula (Name ν κ) κ) (l : List (Var × Formula (Name ν κ) κ)),
        Run ψ φ₀ l := by
  induction n with
  | zero =>
    intro ψ h hn
    rcases QuantifierElimination.choose_subformula ψ h with hq | ⟨v, η, ψ', _, _, _, hc⟩
    · exact ⟨ψ, [], Run.done ψ hq⟩
    · omega
  | succ n ih =>
    intro ψ h hn
    rcases QuantifierElimination.choose_subformula ψ h with hq | ⟨v, η, ψ', hη, hrep, ho, hc⟩
    · exact ⟨ψ, [], Run.done ψ hq⟩
    · obtain ⟨φ₀, l, hrun⟩ := ih ψ' ho (by omega)
      exact ⟨φ₀, (v, η) :: l, Run.step ψ ψ' φ₀ v η l hη hrep hrun⟩

/-- Paper: "This turns φ into a quantifier-free formula φ₀."

For a sentence `φ` without counting quantifiers, some run of the replacements starts from
`φ`, with `∀` read as `¬∃¬`, and ends in a quantifier-free formula.

Paper uses: none -/
theorem QuantifierElimination.step3 {ν κ : Type} (O : Set OrdSym) (φ : Formula ν κ)
    (hφ : φ ∈ (FO2 O : Set (Formula ν κ))) :
    ∃ (φ₀ : Formula (Name ν κ) κ) (l : List (Var × Formula (Name ν κ) κ)),
      Run (start φ) φ₀ l := by
  exact QuantifierElimination.run_exists _ (start φ)
    (QuantifierElimination.onlyEx_start φ hφ.2) rfl

/--
---
conclusion: Lax238815.QuantifierElimination.turns_into_quantifier_free
---
The paper states this without proof, after the description of one replacement.
-/
theorem QuantifierElimination.turns_into_quantifier_free {ν κ : Type} (O : Set OrdSym)
    (φ : Formula ν κ) (hφ : φ ∈ (FO2 O : Set (Formula ν κ))) (_hub : φ.UnaryBinary) :
    ∃ (φ₀ : Formula (Name ν κ) κ) (l : List (Var × Formula (Name ν κ) κ)),
      Run (start φ) φ₀ l := by
  -- paper: "This turns φ into a quantifier-free formula φ₀."
  have h := Lax238815Proofs.QuantifierElimination.step3 O φ hφ
  exact h

/-- A variable is `v` or the variable other than `v`. -/
theorem QuantifierElimination.eq_or_other (w v : Var) : w = v ∨ w = other v := by
  cases v <;> cases w <;> simp [other]

/-- In a model of the sentence set aside for `θ = ∃v η`, the atom `P_θ(u)` and `θ` hold under
the same assignments. -/
theorem QuantifierElimination.aside_sat {ν κ A : Type} [Finite A] [Nonempty A]
    (𝔅 : Struct (Name ν κ) κ A) (v : Var) (η : Formula (Name ν κ) κ)
    (hm : 𝔅.Models (aside (v, η))) (g : Var → A) :
    𝔅.Sat g (fresh v η) ↔ 𝔅.Sat g (.ex v η) := by
  have h := (Lax238815.QuantifierElimination.aside_iff 𝔅 (v, η)).mpr hm g (g (other v))
  rw [Function.update_eq_self] at h
  have h' : (¬ 𝔅.Sat g (fresh v η) ∨ 𝔅.Sat g (.ex v η)) ∧
      (¬ 𝔅.Sat g (.ex v η) ∨ 𝔅.Sat g (fresh v η)) := h
  exact ⟨fun hx => h'.1.resolve_left (not_not.mpr hx),
    fun hy => h'.2.resolve_left (not_not.mpr hy)⟩

/-- An atom over the old names has the same truth value in a structure and in an
expansion. -/
theorem QuantifierElimination.holds_oldAtom {ν κ A : Type} {𝔄 : Struct ν κ A}
    {𝔄' : Struct (Name ν κ) κ A} (hexp : Expands 𝔄 𝔄') (g : Var → A) (a : Atom ν κ) :
    𝔄'.HoldsAtom g (oldAtom a) ↔ 𝔄.HoldsAtom g a := by
  obtain ⟨hc, ho, hr⟩ := hexp
  have hval : ∀ t, 𝔄'.val g t = 𝔄.val g t := by
    intro t
    cases t with
    | var v => rfl
    | const c => exact congrFun hc c
  cases a with
  | eq s t =>
    show 𝔄'.val g s = 𝔄'.val g t ↔ 𝔄.val g s = 𝔄.val g t
    rw [hval, hval]
  | ord o s t =>
    show 𝔄'.ord o (𝔄'.val g s) (𝔄'.val g t) ↔ 𝔄.ord o (𝔄.val g s) (𝔄.val g t)
    rw [hval, hval, ho]
  | rel P ts =>
    show 𝔄'.rel (.old P) (ts.map (𝔄'.val g)) ↔ 𝔄.rel P (ts.map (𝔄.val g))
    rw [hr, (funext hval : 𝔄'.val g = 𝔄.val g)]

/-- The atoms of the replaced subformula occur in the formula, and the atoms after a
replacement are atoms of the formula or of the new subformula. -/
theorem QuantifierElimination.replace_atoms {ν κ : Type} {θ π ψ ψ' : Formula (Name ν κ) κ}
    (hrep : Replace θ π ψ ψ') : θ.atoms ⊆ ψ.atoms ∧ ψ'.atoms ⊆ ψ.atoms ∪ π.atoms := by
  induction hrep with
  | here => exact ⟨subset_rfl, Set.subset_union_right⟩
  | neg _ _ _ ih => exact ih
  | andLeft ψ ψ' ξ _ ih =>
    refine ⟨fun γ hγ => Or.inl (ih.1 hγ), ?_⟩
    rintro γ (hγ | hγ)
    · exact (ih.2 hγ).elim (fun h => Or.inl (Or.inl h)) Or.inr
    · exact Or.inl (Or.inr hγ)
  | andRight ψ ψ' ξ _ ih =>
    refine ⟨fun γ hγ => Or.inr (ih.1 hγ), ?_⟩
    rintro γ (hγ | hγ)
    · exact Or.inl (Or.inl hγ)
    · exact (ih.2 hγ).elim (fun h => Or.inl (Or.inr h)) Or.inr
  | orLeft ψ ψ' ξ _ ih =>
    refine ⟨fun γ hγ => Or.inl (ih.1 hγ), ?_⟩
    rintro γ (hγ | hγ)
    · exact (ih.2 hγ).elim (fun h => Or.inl (Or.inl h)) Or.inr
    · exact Or.inl (Or.inr hγ)
  | orRight ψ ψ' ξ _ ih =>
    refine ⟨fun γ hγ => Or.inr (ih.1 hγ), ?_⟩
    rintro γ (hγ | hγ)
    · exact Or.inl (Or.inl hγ)
    · exact (ih.2 hγ).elim (fun h => Or.inl (Or.inr h)) Or.inr
  | ex _ _ _ _ ih => exact ih

/-- The atoms of the input, with `∀` read as `¬∃¬`, are atoms over the old names. -/
theorem QuantifierElimination.start_atoms {ν κ : Type} (φ : Formula ν κ) :
    ∀ γ ∈ (start φ).atoms, ∃ a : Atom ν κ, γ = oldAtom a := by
  induction φ with
  | verum => intro γ hγ; exact absurd hγ (Set.notMem_empty γ)
  | atom a => intro γ hγ; exact ⟨a, hγ⟩
  | neg _ ih => exact ih
  | and φ ψ ih₁ ih₂ => intro γ hγ; exact hγ.elim (ih₁ γ) (ih₂ γ)
  | or φ ψ ih₁ ih₂ => intro γ hγ; exact hγ.elim (ih₁ γ) (ih₂ γ)
  | ex _ _ ih => exact ih
  | all _ _ ih => exact ih
  | exGe _ _ _ ih => exact ih

/-- Two models of the sentences set aside in a run that agree on the atoms of the formula at
the start of the run agree on the fresh predicates of these sentences. -/
theorem QuantifierElimination.run_unique {ν κ A : Type} [Finite A] [Nonempty A]
    (𝔅 𝔅' : Struct (Name ν κ) κ A) {ψ φ₀ : Formula (Name ν κ) κ}
    {l : List (Var × Formula (Name ν κ) κ)} (hrun : Run ψ φ₀ l)
    (hm : ModelsAside 𝔅 l) (hm' : ModelsAside 𝔅' l)
    (hat : ∀ γ ∈ ψ.atoms, ∀ g, 𝔅.HoldsAtom g γ ↔ 𝔅'.HoldsAtom g γ) :
    ∀ p ∈ l, ∀ a : A,
      𝔅.rel (.sub (.ex p.1 p.2)) [a] ↔ 𝔅'.rel (.sub (.ex p.1 p.2)) [a] := by
  induction hrun with
  | done ψ _ => intro p hp; exact absurd hp List.not_mem_nil
  | step ψ ψ' _ v η l _ hrep _ ih =>
    have hsub := QuantifierElimination.replace_atoms hrep
    have hθ : ∀ g, 𝔅.Sat g (.ex v η) ↔ 𝔅'.Sat g (.ex v η) :=
      FormulaFacts.sat_congr_atoms 𝔅 𝔅' (.ex v η) (fun γ hγ => hat γ (hsub.1 hγ))
    have hfr : ∀ g, 𝔅.Sat g (fresh v η) ↔ 𝔅'.Sat g (fresh v η) := fun g =>
      ((QuantifierElimination.aside_sat 𝔅 v η (hm (v, η) List.mem_cons_self) g).trans
        (hθ g)).trans
        (QuantifierElimination.aside_sat 𝔅' v η (hm' (v, η) List.mem_cons_self) g).symm
    have hat' : ∀ γ ∈ ψ'.atoms, ∀ g, 𝔅.HoldsAtom g γ ↔ 𝔅'.HoldsAtom g γ := by
      intro γ hγ g
      rcases hsub.2 hγ with h | h
      · exact hat γ h g
      · have hγ' : γ = Atom.rel (Name.sub (.ex v η)) [Term.var (other v)] := h
        rw [hγ']
        exact hfr g
    intro p hp a
    rcases List.mem_cons.mp hp with rfl | hp
    · exact hfr (fun _ => a)
    · exact ih (fun q hq => hm q (List.mem_cons_of_mem _ hq))
        (fun q hq => hm' q (List.mem_cons_of_mem _ hq)) hat' p hp a

/-- Satisfaction in the expansion that interprets every fresh predicate `P_θ` as the set of
elements at which `θ` holds; the definition goes by recursion on the formula, through the
formulas that name its fresh predicates. -/
def QuantifierElimination.canonSat {ν κ A : Type} (𝔄 : Struct ν κ A) :
    Formula (Name ν κ) κ → (Var → A) → Prop
  | .verum, _ => True
  | .atom (.eq s t), g => 𝔄.val g s = 𝔄.val g t
  | .atom (.ord o s t), g => 𝔄.ord o (𝔄.val g s) (𝔄.val g t)
  | .atom (.rel (.old P) ts), g => 𝔄.rel P (ts.map (𝔄.val g))
  | .atom (.rel (.sub θ) ts), g =>
      ∃ a, ts.map (𝔄.val g) = [a] ∧ QuantifierElimination.canonSat 𝔄 θ (fun _ => a)
  | .neg φ, g => ¬ QuantifierElimination.canonSat 𝔄 φ g
  | .and φ ψ, g =>
      QuantifierElimination.canonSat 𝔄 φ g ∧ QuantifierElimination.canonSat 𝔄 ψ g
  | .or φ ψ, g =>
      QuantifierElimination.canonSat 𝔄 φ g ∨ QuantifierElimination.canonSat 𝔄 ψ g
  | .ex v φ, g => ∃ a, QuantifierElimination.canonSat 𝔄 φ (Function.update g v a)
  | .all v φ, g => ∀ a, QuantifierElimination.canonSat 𝔄 φ (Function.update g v a)
  | .exGe n v φ, g => ∃ s : Finset A, s.card = n ∧
      ∀ a ∈ s, QuantifierElimination.canonSat 𝔄 φ (Function.update g v a)
termination_by ψ => sizeOf ψ

/-- The expansion that interprets every fresh predicate `P_θ` as the set of elements at
which `θ` holds. -/
def QuantifierElimination.canon {ν κ A : Type} (𝔄 : Struct ν κ A) :
    Struct (Name ν κ) κ A :=
  ⟨fun P => match P with
    | .old P => 𝔄.rel P
    | .sub θ => fun ts => ∃ a, ts = [a] ∧ QuantifierElimination.canonSat 𝔄 θ (fun _ => a),
    𝔄.const, 𝔄.ord⟩

/-- The recursive definition agrees with satisfaction in the structure it defines. -/
theorem QuantifierElimination.canon_sat {ν κ A : Type} (𝔄 : Struct ν κ A)
    (ψ : Formula (Name ν κ) κ) :
    ∀ g : Var → A, (QuantifierElimination.canon 𝔄).Sat g ψ ↔
      QuantifierElimination.canonSat 𝔄 ψ g := by
  have hval : ∀ g : Var → A, (QuantifierElimination.canon 𝔄).val g = 𝔄.val g := by
    intro g
    funext t
    cases t <;> rfl
  induction ψ with
  | verum =>
    intro g
    rw [QuantifierElimination.canonSat]
    exact Iff.rfl
  | atom a =>
    intro g
    cases a with
    | eq s t =>
      rw [QuantifierElimination.canonSat, ← hval g]
      exact Iff.rfl
    | ord o s t =>
      rw [QuantifierElimination.canonSat, ← hval g]
      exact Iff.rfl
    | rel P ts =>
      cases P with
      | old P =>
        rw [QuantifierElimination.canonSat, ← hval g]
        exact Iff.rfl
      | sub θ =>
        rw [QuantifierElimination.canonSat, ← hval g]
        exact Iff.rfl
  | neg φ ih =>
    intro g
    rw [QuantifierElimination.canonSat]
    exact not_congr (ih g)
  | and φ ψ ih₁ ih₂ =>
    intro g
    rw [QuantifierElimination.canonSat]
    exact and_congr (ih₁ g) (ih₂ g)
  | or φ ψ ih₁ ih₂ =>
    intro g
    rw [QuantifierElimination.canonSat]
    exact or_congr (ih₁ g) (ih₂ g)
  | ex v φ ih =>
    intro g
    rw [QuantifierElimination.canonSat]
    exact exists_congr fun a => ih _
  | all v φ ih =>
    intro g
    rw [QuantifierElimination.canonSat]
    exact forall_congr' fun a => ih _
  | exGe n v φ ih =>
    intro g
    rw [QuantifierElimination.canonSat]
    exact exists_congr fun s =>
      and_congr Iff.rfl (forall_congr' fun a => forall_congr' fun _ => ih _)

/-- In the structure that interprets `P_θ` as the set of elements at which `θ` holds, the
atom `P_θ(u)` and `θ = ∃v η` hold under the same assignments. -/
theorem QuantifierElimination.canon_fresh {ν κ A : Type} (𝔄 : Struct ν κ A) (v : Var)
    (η : Formula (Name ν κ) κ) (g : Var → A) :
    (QuantifierElimination.canon 𝔄).Sat g (fresh v η) ↔
      (QuantifierElimination.canon 𝔄).Sat g (.ex v η) := by
  have hupd : ∀ b : A,
      Function.update (fun _ : Var => g (other v)) v b = Function.update g v b := by
    intro b
    funext w
    rcases QuantifierElimination.eq_or_other w v with hw | hw
    · rw [hw, Function.update_self, Function.update_self]
    · rw [hw, Function.update_of_ne (QuantifierElimination.other_ne v),
        Function.update_of_ne (QuantifierElimination.other_ne v)]
  show (∃ a, [g (other v)] = [a] ∧
      QuantifierElimination.canonSat 𝔄 (.ex v η) (fun _ => a)) ↔
    ∃ b, (QuantifierElimination.canon 𝔄).Sat (Function.update g v b) η
  constructor
  · rintro ⟨a, ha, hs⟩
    have ha' : g (other v) = a := List.head_eq_of_cons_eq ha
    rw [← ha'] at hs
    obtain ⟨b, hb⟩ := (QuantifierElimination.canon_sat 𝔄 (.ex v η) _).mpr hs
    rw [hupd b] at hb
    exact ⟨b, hb⟩
  · rintro ⟨b, hb⟩
    rw [← hupd b] at hb
    exact ⟨g (other v), rfl, (QuantifierElimination.canon_sat 𝔄 (.ex v η) _).mp ⟨b, hb⟩⟩

/-- The structure that interprets every `P_θ` as the set of elements at which `θ` holds is a
model of every sentence set aside. -/
theorem QuantifierElimination.canon_models {ν κ A : Type} [Finite A] [Nonempty A]
    (𝔄 : Struct ν κ A) (p : Var × Formula (Name ν κ) κ) :
    (QuantifierElimination.canon 𝔄).Models (aside p) := by
  obtain ⟨v, η⟩ := p
  refine (Lax238815.QuantifierElimination.aside_iff (QuantifierElimination.canon 𝔄)
    (v, η)).mp ?_
  intro g a
  have h := QuantifierElimination.canon_fresh 𝔄 v η (Function.update g (other v) a)
  show (¬ (QuantifierElimination.canon 𝔄).Sat (Function.update g (other v) a) (fresh v η) ∨
      (QuantifierElimination.canon 𝔄).Sat (Function.update g (other v) a) (.ex v η)) ∧
    (¬ (QuantifierElimination.canon 𝔄).Sat (Function.update g (other v) a) (.ex v η) ∨
      (QuantifierElimination.canon 𝔄).Sat (Function.update g (other v) a) (fresh v η))
  by_cases hx : (QuantifierElimination.canon 𝔄).Sat (Function.update g (other v) a)
      (fresh v η)
  · exact ⟨Or.inr (h.mp hx), Or.inr hx⟩
  · exact ⟨Or.inl hx, Or.inl (fun hy => hx (h.mpr hy))⟩

/-- Paper: "Every structure expands in exactly one way to a model of the sentences set
aside,"

A structure has an expansion that is a model of the sentences set aside in a run, and in any
two such expansions the fresh predicates of these sentences hold for the same elements.

The sentence cites nothing; listing `aside_iff` under `Paper uses` is a reading of the paper's
"i.e.": each sentence set aside is `∀u (P_θ(u) ↔ θ)`, "i.e." the displayed conjunction.

Paper uses: Lax238815.QuantifierElimination.aside_iff -/
theorem QuantifierElimination.step4 {ν κ A : Type} [Finite A] [Nonempty A]
    (φ : Formula ν κ) (φ₀ : Formula (Name ν κ) κ) (l : List (Var × Formula (Name ν κ) κ))
    (hrun : Run (start φ) φ₀ l) (𝔄 : Struct ν κ A) :
    (∃ 𝔄' : Struct (Name ν κ) κ A, Expands 𝔄 𝔄' ∧ ModelsAside 𝔄' l) ∧
      ∀ 𝔄' 𝔄'' : Struct (Name ν κ) κ A,
        Expands 𝔄 𝔄' → ModelsAside 𝔄' l → Expands 𝔄 𝔄'' → ModelsAside 𝔄'' l →
          ∀ p ∈ l, ∀ a : A,
            𝔄'.rel (.sub (.ex p.1 p.2)) [a] ↔ 𝔄''.rel (.sub (.ex p.1 p.2)) [a] := by
  refine ⟨⟨QuantifierElimination.canon 𝔄, ⟨rfl, rfl, fun _ => rfl⟩,
    fun p _ => QuantifierElimination.canon_models 𝔄 p⟩, ?_⟩
  intro 𝔄' 𝔄'' hexp' hm' hexp'' hm''
  refine QuantifierElimination.run_unique 𝔄' 𝔄'' hrun hm' hm'' ?_
  intro γ hγ g
  obtain ⟨a, rfl⟩ := QuantifierElimination.start_atoms φ γ hγ
  exact (QuantifierElimination.holds_oldAtom hexp' g a).trans
    (QuantifierElimination.holds_oldAtom hexp'' g a).symm

/--
---
conclusion: Lax238815.QuantifierElimination.unique_expansion
assumptions:
  - Lax238815.QuantifierElimination.aside_iff
---
The paper states this without proof.
The evident argument: each sentence set aside says `∀u (P_θ(u) ↔ θ)`, which fixes the fresh
predicate `P_θ`, in the order of the replacements.
-/
theorem QuantifierElimination.unique_expansion {ν κ A : Type} [Finite A] [Nonempty A]
    (O : Set OrdSym) (φ : Formula ν κ) (_hφ : φ ∈ (FO2 O : Set (Formula ν κ)))
    (_hub : φ.UnaryBinary)
    (φ₀ : Formula (Name ν κ) κ) (l : List (Var × Formula (Name ν κ) κ))
    (hrun : Run (start φ) φ₀ l) (𝔄 : Struct ν κ A) :
    (∃ 𝔄' : Struct (Name ν κ) κ A, Expands 𝔄 𝔄' ∧ ModelsAside 𝔄' l) ∧
      ∀ 𝔄' 𝔄'' : Struct (Name ν κ) κ A,
        Expands 𝔄 𝔄' → ModelsAside 𝔄' l → Expands 𝔄 𝔄'' → ModelsAside 𝔄'' l →
          ∀ p ∈ l, ∀ a : A,
            𝔄'.rel (.sub (.ex p.1 p.2)) [a] ↔ 𝔄''.rel (.sub (.ex p.1 p.2)) [a] := by
  -- paper: "Every structure expands in exactly one way to a model of the sentences set
  -- aside,"
  have h := Lax238815Proofs.QuantifierElimination.step4 φ φ₀ l hrun 𝔄
  exact h

/-- The input, with `∀` read as `¬∃¬`, holds in an expansion under the assignments under
which the input holds in the structure. -/
theorem QuantifierElimination.sat_start {ν κ A : Type} {𝔄 : Struct ν κ A}
    {𝔄' : Struct (Name ν κ) κ A} (hexp : Expands 𝔄 𝔄') (φ : Formula ν κ) :
    ∀ g : Var → A, 𝔄'.Sat g (start φ) ↔ 𝔄.Sat g φ := by
  induction φ with
  | verum => intro g; exact Iff.rfl
  | atom a => intro g; exact QuantifierElimination.holds_oldAtom hexp g a
  | neg φ ih => intro g; exact not_congr (ih g)
  | and φ ψ ih₁ ih₂ => intro g; exact and_congr (ih₁ g) (ih₂ g)
  | or φ ψ ih₁ ih₂ => intro g; exact or_congr (ih₁ g) (ih₂ g)
  | ex v φ ih => intro g; exact exists_congr fun a => ih _
  | all v φ ih =>
    intro g
    show (¬ ∃ a, ¬ 𝔄'.Sat (Function.update g v a) (start φ)) ↔
      ∀ a, 𝔄.Sat (Function.update g v a) φ
    rw [not_exists]
    exact forall_congr' fun a => not_not.trans (ih _)
  | exGe n v φ ih =>
    intro g
    exact exists_congr fun s =>
      and_congr Iff.rfl (forall_congr' fun a => forall_congr' fun _ => ih _)

/-- Replacing a subformula by a formula that holds under the same assignments keeps the
truth of the formula around it. -/
theorem QuantifierElimination.replace_sat {ν κ A : Type} {𝔅 : Struct (Name ν κ) κ A}
    {θ π ψ ψ' : Formula (Name ν κ) κ} (h : ∀ g, 𝔅.Sat g θ ↔ 𝔅.Sat g π)
    (hrep : Replace θ π ψ ψ') : ∀ g, 𝔅.Sat g ψ ↔ 𝔅.Sat g ψ' := by
  induction hrep with
  | here => exact h
  | neg ψ ψ' _ ih => intro g; exact not_congr (ih g)
  | andLeft ψ ψ' ξ _ ih => intro g; exact and_congr (ih g) Iff.rfl
  | andRight ψ ψ' ξ _ ih => intro g; exact and_congr Iff.rfl (ih g)
  | orLeft ψ ψ' ξ _ ih => intro g; exact or_congr (ih g) Iff.rfl
  | orRight ψ ψ' ξ _ ih => intro g; exact or_congr Iff.rfl (ih g)
  | ex w ψ ψ' _ ih => intro g; exact exists_congr fun a => ih _

/-- In a model of the sentences set aside in a run, the formula at the start of the run and
the formula at its end hold under the same assignments. -/
theorem QuantifierElimination.run_sat {ν κ A : Type} [Finite A] [Nonempty A]
    {𝔅 : Struct (Name ν κ) κ A} {ψ φ₀ : Formula (Name ν κ) κ}
    {l : List (Var × Formula (Name ν κ) κ)} (hrun : Run ψ φ₀ l) (hm : ModelsAside 𝔅 l) :
    ∀ g, 𝔅.Sat g ψ ↔ 𝔅.Sat g φ₀ := by
  induction hrun with
  | done ψ _ => intro g; exact Iff.rfl
  | step ψ ψ' φ₀ v η l _ hrep _ ih =>
    intro g
    have h1 : ∀ g, 𝔅.Sat g (.ex v η) ↔ 𝔅.Sat g (fresh v η) := fun g =>
      (QuantifierElimination.aside_sat 𝔅 v η (hm (v, η) List.mem_cons_self) g).symm
    exact (QuantifierElimination.replace_sat h1 hrep g).trans
      (ih (fun p hp => hm p (List.mem_cons_of_mem _ hp)) g)

/-- Paper: "and there φ₀ is equivalent to φ, whatever the values of x and y."

In an expansion of `𝔄` that is a model of the sentences set aside in a run, the formula `φ₀`
holds under `x ↦ a`, `y ↦ b` if and only if `φ` holds in `𝔄` under this assignment.

The sentence cites nothing; listing `aside_iff` under `Paper uses` is a reading of the paper's
"i.e.": each sentence set aside is `∀u (P_θ(u) ↔ θ)`, "i.e." the displayed conjunction.

Paper uses: Lax238815.QuantifierElimination.aside_iff -/
theorem QuantifierElimination.step5 {ν κ A : Type} [Finite A] [Nonempty A]
    (φ : Formula ν κ) (φ₀ : Formula (Name ν κ) κ) (l : List (Var × Formula (Name ν κ) κ))
    (hrun : Run (start φ) φ₀ l) (𝔄 : Struct ν κ A)
    (𝔄' : Struct (Name ν κ) κ A) (hexp : Expands 𝔄 𝔄') (hmod : ModelsAside 𝔄' l)
    (a b : A) :
    𝔄'.Sat (asg a b) φ₀ ↔ 𝔄.Sat (asg a b) φ := by
  exact (QuantifierElimination.run_sat hrun hmod (asg a b)).symm.trans
    (QuantifierElimination.sat_start hexp φ (asg a b))

/--
---
conclusion: Lax238815.QuantifierElimination.equivalent_there
assumptions:
  - Lax238815.QuantifierElimination.aside_iff
---
The paper states this without proof.
The evident argument: each sentence set aside says `∀u (P_θ(u) ↔ θ)`, so every replacement of
`θ` by `P_θ(u)` keeps the truth of the formula.
-/
theorem QuantifierElimination.equivalent_there {ν κ A : Type} [Finite A] [Nonempty A]
    (O : Set OrdSym) (φ : Formula ν κ) (_hφ : φ ∈ (FO2 O : Set (Formula ν κ)))
    (_hub : φ.UnaryBinary)
    (φ₀ : Formula (Name ν κ) κ) (l : List (Var × Formula (Name ν κ) κ))
    (hrun : Run (start φ) φ₀ l) (𝔄 : Struct ν κ A)
    (𝔄' : Struct (Name ν κ) κ A) (hexp : Expands 𝔄 𝔄') (hmod : ModelsAside 𝔄' l)
    (a b : A) :
    𝔄'.Sat (asg a b) φ₀ ↔ 𝔄.Sat (asg a b) φ := by
  -- paper: "and there φ₀ is equivalent to φ, whatever the values of x and y."
  have h := Lax238815Proofs.QuantifierElimination.step5 φ φ₀ l hrun 𝔄 𝔄' hexp hmod a b
  exact h

/-- Paper: "Every structure expands … to a model of the sentences set aside,"

A structure has an expansion that is a model of the sentences set aside in a run. This is only
the existence half of the clause; the uniqueness half is not needed for faithfulness.

Paper uses: Lax238815.QuantifierElimination.unique_expansion -/
theorem QuantifierElimination.step6 {ν κ A : Type} [Finite A] [Nonempty A]
    (O : Set OrdSym) (φ : Formula ν κ) (hφ : φ ∈ (FO2 O : Set (Formula ν κ)))
    (hub : φ.UnaryBinary)
    (φ₀ : Formula (Name ν κ) κ) (l : List (Var × Formula (Name ν κ) κ))
    (hrun : Run (start φ) φ₀ l) (𝔄 : Struct ν κ A) :
    ∃ 𝔄' : Struct (Name ν κ) κ A, Expands 𝔄 𝔄' ∧ ModelsAside 𝔄' l := by
  exact (Lax238815.QuantifierElimination.unique_expansion O φ hφ hub φ₀ l hrun 𝔄).1

/-- Paper: "and there φ₀ is equivalent to φ, whatever the values of x and y."

In an expansion of `𝔄` that is a model of the sentences set aside in a run, the formula `φ₀`
holds under `x ↦ a`, `y ↦ b` if and only if `φ` holds in `𝔄` under this assignment.

Paper uses: Lax238815.QuantifierElimination.equivalent_there -/
theorem QuantifierElimination.step7 {ν κ A : Type} [Finite A] [Nonempty A]
    (O : Set OrdSym) (φ : Formula ν κ) (hφ : φ ∈ (FO2 O : Set (Formula ν κ)))
    (hub : φ.UnaryBinary)
    (φ₀ : Formula (Name ν κ) κ) (l : List (Var × Formula (Name ν κ) κ))
    (hrun : Run (start φ) φ₀ l) (𝔄 : Struct ν κ A)
    (𝔄' : Struct (Name ν κ) κ A) (hexp : Expands 𝔄 𝔄') (hmod : ModelsAside 𝔄' l)
    (a b : A) :
    𝔄'.Sat (asg a b) φ₀ ↔ 𝔄.Sat (asg a b) φ := by
  exact Lax238815.QuantifierElimination.equivalent_there O φ hφ hub φ₀ l hrun 𝔄 𝔄' hexp hmod
    a b

/-- Paper: "No step reinterprets a distinguished symbol, so all structures stay ordered."

Two structures that interpret the distinguished symbols in the same way are both ordered or
both not ordered.

Paper uses: none -/
theorem QuantifierElimination.step8 {ν κ A : Type} (O : Set OrdSym) (𝔄 : Struct ν κ A)
    (𝔄' : Struct (Name ν κ) κ A) (hord : 𝔄'.ord = 𝔄.ord) :
    Ordered O 𝔄 ↔ Ordered O 𝔄' := by
  unfold Ordered
  rw [hord]

/-- Not in the paper: the restriction of a structure over the names of Step 4 to the old
names, for the direction from a model of the output, which the paper leaves unsaid. -/
def QuantifierElimination.reduct {ν κ A : Type} (𝔄' : Struct (Name ν κ) κ A) :
    Struct ν κ A :=
  ⟨fun P => 𝔄'.rel (.old P), 𝔄'.const, 𝔄'.ord⟩

/-- Not in the paper: a formula holds in a structure, that is, under every assignment, if and
only if it holds whatever the values of `x` and `y`; an assignment is given by these two
values.

Paper uses: none -/
theorem QuantifierElimination.models_iff_values {ν κ A : Type} (𝔄 : Struct ν κ A)
    (ψ : Formula ν κ) :
    𝔄.Models ψ ↔ ∀ a b : A, 𝔄.Sat (asg a b) ψ := by
  constructor
  · intro h a b
    exact h (asg a b)
  · intro h g
    rw [← FormulaFacts.asg_eta g]
    exact h (g .x) (g .y)

/-- Not in the paper: the sentence `∀x∀y ψ` holds in a structure if and only if `ψ` holds
whatever the values of `x` and `y`.

Paper uses: none -/
theorem QuantifierElimination.all_all_iff_values {ν κ A : Type} (𝔄 : Struct ν κ A)
    (ψ : Formula ν κ) :
    𝔄.Models (.all .x (.all .y ψ)) ↔ ∀ a b : A, 𝔄.Sat (asg a b) ψ := by
  constructor
  · intro h a b
    exact (FormulaFacts.sat_universal 𝔄 (asg a b) ψ).1 (h (asg a b)) a b
  · intro h g
    exact (FormulaFacts.sat_universal 𝔄 g ψ).2 h

/--
---
conclusion: Lax238815.QuantifierElimination.faithful_output
assumptions:
  - Lax238815.QuantifierElimination.unique_expansion
  - Lax238815.QuantifierElimination.equivalent_there
---
Every structure expands to a model of the sentences set aside, and in such an expansion `φ₀`
is equivalent to `φ`, whatever the values of `x` and `y`; so the output is faithful.
Not in the paper: the two directions; an ordered model of `φ` expands to an ordered model of
`∀x∀y φ₀` and of the sentences set aside, and an ordered model of these, restricted to the old
names, is an ordered model of `φ`.
-/
theorem QuantifierElimination {ν κ : Type} (O : Set OrdSym) (φ : Formula ν κ)
    (hφ : φ ∈ (FO2 O : Set (Formula ν κ))) (hub : φ.UnaryBinary)
    (φ₀ : Formula (Name ν κ) κ) (l : List (Var × Formula (Name ν κ) κ))
    (hrun : Run (start φ) φ₀ l) :
    Faithful (fun A => ModelOn O A φ)
      (fun (_ : Unit) A => ∃ 𝔄' : Struct (Name ν κ) κ A, IsOutputModel O φ₀ l 𝔄') := by
  -- not in the paper: by the definition of a faithful step, `A` is a finite set with at
  -- least two elements; such a set is non-empty
  intro A _ hA
  have hne : Nonempty A := (Nat.card_pos_iff.mp (lt_of_lt_of_le Nat.zero_lt_two hA)).1
  show ModelOn O A φ ↔ ∃ _ : Unit, ∃ 𝔄' : Struct (Name ν κ) κ A, IsOutputModel O φ₀ l 𝔄'
  -- paper: "Every structure expands … to a model of the sentences set aside,"
  have h6 : ∀ 𝔄 : Struct ν κ A,
      ∃ 𝔄' : Struct (Name ν κ) κ A, Expands 𝔄 𝔄' ∧ ModelsAside 𝔄' l :=
    fun 𝔄 => Lax238815Proofs.QuantifierElimination.step6 O φ hφ hub φ₀ l hrun 𝔄
  -- paper: "and there φ₀ is equivalent to φ, whatever the values of x and y."
  have h7 : ∀ (𝔄 : Struct ν κ A) (𝔄' : Struct (Name ν κ) κ A),
      Expands 𝔄 𝔄' → ModelsAside 𝔄' l →
        ∀ a b : A, (𝔄'.Sat (asg a b) φ₀ ↔ 𝔄.Sat (asg a b) φ) :=
    fun 𝔄 𝔄' hexp hmod a b =>
      Lax238815Proofs.QuantifierElimination.step7 O φ hφ hub φ₀ l hrun 𝔄 𝔄' hexp hmod a b
  -- paper: "So the conjunction of ∀x∀y φ₀ and of the sentences set aside is a faithful
  -- output."
  constructor
  · -- not in the paper: the direction from an ordered model `𝔄` of `φ`, left unsaid; its
    -- expansion `𝔄'` is an ordered model of the output
    rintro ⟨𝔄, hord, hmod⟩
    obtain ⟨𝔄', hexp, haside⟩ := h6 𝔄
    -- paper: "No step reinterprets a distinguished symbol, so all structures stay ordered."
    have hord' : Ordered O 𝔄' :=
      (Lax238815Proofs.QuantifierElimination.step8 O 𝔄 𝔄' hexp.2.1).mp hord
    -- `φ` holds in `𝔄` whatever the values of `x` and `y`, hence so does `φ₀` in `𝔄'`
    have hall : 𝔄'.Models (.all .x (.all .y φ₀)) :=
      (Lax238815Proofs.QuantifierElimination.all_all_iff_values 𝔄' φ₀).mpr fun a b =>
        (h7 𝔄 𝔄' hexp haside a b).mpr
          ((Lax238815Proofs.QuantifierElimination.models_iff_values 𝔄 φ).mp hmod a b)
    exact ⟨(), 𝔄', And.intro hord' (And.intro hall haside)⟩
  · -- not in the paper: the direction from an ordered model `𝔄'` of the output, left
    -- unsaid; its restriction to the old names is an ordered model of `φ`
    rintro ⟨_, 𝔄', hord', hall, haside⟩
    -- `𝔄'` and its restriction agree on the constants, the distinguished symbols and the
    -- old names
    have hexp : Expands (Lax238815Proofs.QuantifierElimination.reduct 𝔄') 𝔄' :=
      ⟨rfl, rfl, fun _ => rfl⟩
    -- paper: "No step reinterprets a distinguished symbol, so all structures stay ordered."
    have hord : Ordered O (Lax238815Proofs.QuantifierElimination.reduct 𝔄') :=
      (Lax238815Proofs.QuantifierElimination.step8 O _ 𝔄' hexp.2.1).mpr hord'
    -- `φ₀` holds in `𝔄'` whatever the values of `x` and `y`, hence so does `φ` in the
    -- restriction of `𝔄'` to the old names
    have hmod : (Lax238815Proofs.QuantifierElimination.reduct 𝔄').Models φ :=
      (Lax238815Proofs.QuantifierElimination.models_iff_values _ φ).mpr fun a b =>
        (h7 _ 𝔄' hexp haside a b).mp
          ((Lax238815Proofs.QuantifierElimination.all_all_iff_values 𝔄' φ₀).mp hall a b)
    exact ⟨Lax238815Proofs.QuantifierElimination.reduct 𝔄', And.intro hord hmod⟩

end Lax238815Proofs
