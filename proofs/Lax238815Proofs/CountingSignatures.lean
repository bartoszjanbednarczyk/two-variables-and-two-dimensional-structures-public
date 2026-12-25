import Mathlib.Tactic
import Lax238815.CountingSignatures
import Lax238815.EqualConstants
import Lax238815.ArityFaithful
import Lax238815.ConstantElimination
import Lax238815.QuantifierElimination
import Lax238815.CountingOrderSuccessor
import Lax238815Proofs.CodeFacts
import Lax238815Proofs.PolyTimeClosure
import Lax238815Proofs.PolyTimeIteration
import Lax238815Proofs.StepsOnTokens
import Lax238815Proofs.FormulaFacts

set_option linter.unusedVariables.analyzeTactics true

/-!
# Eliminating constants and predicates of arity other than 1 and 2, with counting

Corollary A.2: a nondeterministic polynomial-time procedure turns a sentence `φ` of `C²[O]`
into sentences of `C²[O]` without constants whose predicates have arity `1` or `2`, one of
which has a finite ordered model if and only if `φ` has one; hence finite satisfiability of
`C²[{⪯, S}]` is decidable. The paper runs only Steps 1 to 3 of the reduction to Scott normal
form: Step 1 does not depend on the quantifiers, Steps 2 and 3 only replace atoms, so that
they are faithful for sentences with counting quantifiers as well, and none of the three
steps needs a second element in the domain. For the second part, all runs are tried and
each output is tested by the theorem of Charatonik and Witkowski.
-/

namespace Lax238815Proofs

open Lax434930.PolynomialTime
open Lax238815.Syntax Lax238815.Semantics Lax238815.OrderedStructures
open Lax238815.SentenceCodes Lax238815.PolynomialTime Lax238815.Numbering
open Lax238815.FaithfulSteps Lax238815.EqualConstants Lax238815.ArityReduction
open Lax238815.ConstantElimination

variable {ν κ : Type}

/-- `ψ` is the conjunction of the sentences of the set `S`, in some order and possibly with
repetitions: the conjunction of a list whose members are exactly the sentences of `S`. Only
a finite `S` has such a conjunction. -/
def CountingSignatures.IsConj (S : Set (Formula ν κ)) (ψ : Formula ν κ) : Prop :=
  ∃ l : List (Formula ν κ), (∀ σ, σ ∈ l ↔ σ ∈ S) ∧ ψ = Formula.bigAnd l

/-- `φ₂` is the output of Step 2 for the current sentence `φ`: the conjunction of
`∀x∀y φ̂` and of the sentences `(♥)` for all `γ ∈ Γ⁺` and all substitutions `ρ`. -/
def CountingSignatures.ArityOutput (φ : Formula ν κ) (φ₂ : Formula (ν ⊕ Atom ν κ) κ) : Prop :=
  CountingSignatures.IsConj
    {σ | σ = Formula.all Var.x (Formula.all Var.y (hat φ)) ∨
      ∃ γ ∈ GammaPlus φ, ∃ ρ, IsSubst φ ρ ∧ σ = heart γ ρ} φ₂

/-- `φ₃` is an output of Step 3 for the current sentence `φ`: the conjunction of a sentence
`φ'` obtained from `φ` by eliminating the constants from its atoms and of the conjuncts
added for the constants of `φ`. -/
def CountingSignatures.ConstOutput [DecidableEq κ] (φ : Formula ν κ)
    (φ₃ : Formula (ν ⊕ κ) κ) : Prop :=
  ∃ φ' : Formula (ν ⊕ κ) κ, Elim φ φ' ∧
    CountingSignatures.IsConj {σ | σ = φ' ∨ σ ∈ Added φ} φ₃

/-- `ψ` is an output of Steps 1 to 3 on `φ` for the guess `r` of Step 1: Step 1 replaces
every constant `c` by `r c`, Step 2 turns the result into `φ₂`, Step 3 turns `φ₂` into `φ₃`,
and `ψ` is `φ₃` with its predicate names numbered by an injective map. -/
def CountingSignatures.RunOutput (φ : Formula ℕ ℕ) (r : ℕ → ℕ) (ψ : Formula ℕ ℕ) : Prop :=
  ∃ (φ₂ : Formula (ℕ ⊕ Atom ℕ ℕ) ℕ) (φ₃ : Formula ((ℕ ⊕ Atom ℕ ℕ) ⊕ ℕ) ℕ)
    (f : (ℕ ⊕ Atom ℕ ℕ) ⊕ ℕ → ℕ),
    CountingSignatures.ArityOutput (ren r φ) φ₂ ∧ CountingSignatures.ConstOutput φ₂ φ₃ ∧
      Function.Injective f ∧ ψ = number f id φ₃

/-- A formula under `∀x∀y` is a sentence. -/
theorem CountingSignatures.isSentence_all_all (φ : Formula ν κ) :
    (Formula.all Var.x (Formula.all Var.y φ)).IsSentence := by
  refine Set.eq_empty_iff_forall_notMem.2 fun v hv => ?_
  simp only [Formula.freeVars, Set.mem_sdiff, Set.mem_singleton_iff] at hv
  cases v
  · exact hv.2 rfl
  · exact hv.1.2 rfl

/-- The output of Step 2 has the constants of its input. -/
theorem CountingSignatures.consts_arityOutput (φ : Formula ν κ) (φ₂ : Formula (ν ⊕ Atom ν κ) κ)
    (h₂ : CountingSignatures.ArityOutput φ φ₂) : φ₂.consts = φ.consts := by
  classical
  obtain ⟨l, hl, rfl⟩ := h₂
  ext c
  constructor
  · rintro ⟨b, hb, hc⟩
    obtain ⟨σ, hσ, hbσ⟩ := (FormulaFacts.mem_atoms_bigAnd l b).1 hb
    rcases (hl σ).1 hσ with rfl | ⟨γ, _, ρ, hρ, rfl⟩
    · simp only [Formula.atoms] at hbσ
      obtain ⟨a, ha, hba⟩ := (FormulaFacts.mem_atoms_hat φ b).1 hbσ
      refine ⟨a, ha, ?_⟩
      rcases FormulaFacts.atoms_hatAtom a b hba with ⟨s, t, rfl, rfl⟩ | ⟨o, s, t, rfl, rfl⟩ |
        ⟨R, ts, rfl, _, rfl⟩ | ⟨R, ts, rfl, _, rfl⟩
      · exact hc
      · exact hc
      · exact hc
      · obtain ⟨t, ht, hct⟩ := hc
        simp only [Atom.terms, List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl <;> simp [Term.x, Term.y, Term.consts] at hct
    · rw [StepsOnTokens.atoms_heart] at hbσ
      obtain ⟨t, ht, hct⟩ := hc
      rcases hbσ with rfl | rfl
      · simp only [Atom.terms, List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl <;> simp [Term.x, Term.y, Term.consts] at hct
      · simp only [Atom.terms, List.mem_cons, List.not_mem_nil, or_false] at ht
        have key : ∀ v, c ∈ (ρ v).consts → c ∈ φ.consts := by
          intro v hv
          rcases hρ v with ⟨v', hv'⟩ | ⟨d, hd, hd'⟩
          · rw [hv'] at hv; simp [Term.consts] at hv
          · rw [hd'] at hv
            simp only [Term.consts, Set.mem_singleton_iff] at hv
            rw [hv]; exact hd
        rcases ht with rfl | rfl
        · exact key _ hct
        · exact key _ hct
  · rintro ⟨a, ha, hc⟩
    by_cases hΓ : ∃ R ts, a = Atom.rel R ts ∧ (ts.length = 0 ∨ 3 ≤ ts.length)
    · -- the constant occurs in the sentence `(♥)` for `a` and the substitution `x ↦ c`
      have haΓ : a ∈ GammaPlus φ := by
        obtain ⟨R, ts, rfl, hts⟩ := hΓ
        exact ⟨_, ⟨ha, R, ts, rfl, hts⟩, Term.var, fun v => Or.inl ⟨v, rfl⟩,
          (FormulaFacts.substAtom_var _).symm⟩
      let ρ : Var → Term κ := fun v => if v = Var.x then Term.const c else Term.var v
      have hρ : IsSubst φ ρ := by
        intro v
        by_cases hv : v = Var.x
        · exact Or.inr ⟨c, ⟨a, ha, hc⟩, by simp [ρ, hv]⟩
        · exact Or.inl ⟨v, by simp [ρ, hv]⟩
      have hmem : heart a ρ ∈ l := (hl _).2 (Or.inr ⟨a, haΓ, ρ, hρ, rfl⟩)
      refine ⟨Atom.rel (Sum.inr a) [ρ Var.x, ρ Var.y],
        (FormulaFacts.mem_atoms_bigAnd l _).2 ⟨_, hmem, ?_⟩, ρ Var.x, ?_, ?_⟩
      · rw [StepsOnTokens.atoms_heart]; exact Or.inr rfl
      · simp [Atom.terms]
      · simp [ρ, Term.consts]
    · -- the atom is kept in `φ̂`
      have hmem : Formula.all Var.x (Formula.all Var.y (hat φ)) ∈ l := (hl _).2 (Or.inl rfl)
      have : ∃ b ∈ (hatAtom a).atoms, b.terms = a.terms := by
        cases a with
        | eq s t => exact ⟨Atom.eq s t, by simp [hatAtom, Formula.atoms], rfl⟩
        | ord o s t => exact ⟨Atom.ord o s t, by simp [hatAtom, Formula.atoms], rfl⟩
        | rel R ts =>
            have h : ¬ (ts.length = 0 ∨ 3 ≤ ts.length) := fun h => hΓ ⟨R, ts, rfl, h⟩
            refine ⟨Atom.rel (Sum.inl R) ts, ?_, rfl⟩
            simp only [hatAtom, if_neg h, Formula.rel, Formula.atoms, Set.mem_singleton_iff]
      obtain ⟨b, hb, hterms⟩ := this
      refine ⟨b, (FormulaFacts.mem_atoms_bigAnd l _).2 ⟨_, hmem, ?_⟩, ?_⟩
      · simp only [Formula.atoms]
        exact (FormulaFacts.mem_atoms_hat φ b).2 ⟨a, ha, hb⟩
      · obtain ⟨t, ht, hct⟩ := hc
        exact ⟨t, hterms ▸ ht, hct⟩

/-- Numbering the predicate names keeps a sentence of `C²[O]` without constants whose
predicates have arity `1` or `2` such a sentence. -/
theorem CountingSignatures.number_form (O : Set OrdSym) (f : ν → ℕ) (φ : Formula ν ℕ)
    (hφ : φ ∈ (C2 O : Set (Formula ν ℕ))) (hub : φ.UnaryBinary) :
    number f id φ ∈ (C2 O : Set (Formula ℕ ℕ)) ∧ (number f id φ).UnaryBinary := by
  have hterm : ∀ t : Term ℕ, numberTerm id t = t := fun t => by cases t <;> rfl
  have hterms : ∀ a : Atom ν ℕ, (numberAtom f id a).terms = a.terms := by
    intro a
    cases a with
    | eq s t => simp [numberAtom, Atom.terms, hterm]
    | ord o s t => simp [numberAtom, Atom.terms, hterm]
    | rel R ts =>
        simp only [numberAtom, Atom.terms]
        exact (List.map_congr_left fun t _ => hterm t).trans (List.map_id ts)
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [Formula.IsSentence, FormulaFacts.freeVars_number]
    exact hφ.1
  · rintro o ⟨s, t, hst⟩
    obtain ⟨a, ha, hab⟩ := (FormulaFacts.mem_atoms_number f id φ _).1 hst
    cases a with
    | eq s' t' => simp [numberAtom] at hab
    | ord o' s' t' =>
        simp only [numberAtom, Atom.ord.injEq] at hab
        exact hφ.2 ⟨s', t', hab.1 ▸ ha⟩
    | rel R ts => simp [numberAtom] at hab
  · refine Set.eq_empty_iff_forall_notMem.2 fun c hc => ?_
    obtain ⟨b, hb, t, ht, hct⟩ := hc
    obtain ⟨a, ha, rfl⟩ := (FormulaFacts.mem_atoms_number f id φ b).1 hb
    rw [hterms] at ht
    have : c ∈ φ.consts := ⟨a, ha, t, ht, hct⟩
    rw [hub.1] at this
    exact this
  · rintro p ⟨ts, hts, hlen⟩
    obtain ⟨a, ha, hab⟩ := (FormulaFacts.mem_atoms_number f id φ _).1 hts
    cases a with
    | eq s' t' => simp [numberAtom] at hab
    | ord o' s' t' => simp [numberAtom] at hab
    | rel R ts' =>
        simp only [numberAtom, Atom.rel.injEq] at hab
        refine hub.2 (R, p.2) ⟨ts', ha, ?_⟩
        rw [← hlen, ← hab.2, List.length_map]

namespace CountingSignatures

open Polynomial Lax238815Proofs.PolyTimeBasics Lax238815Proofs.PolyTimeClosure
open Lax238815Proofs.PolyTimeIteration Lax238815Proofs.StepsOnTokens

attribute [local instance] tokFintype CodeFacts.tokenDecEq

/-- The conjunction of `l2 φ` is an output of Step 2. -/
theorem arityOutput (φ : Formula ν κ) : ArityOutput φ (Formula.bigAnd (l2 φ)) := by
  refine ⟨l2 φ, fun σ => ?_, rfl⟩
  simp only [l2, heartList, List.mem_cons, List.mem_flatMap, List.mem_map, mem_g1List,
    Set.mem_ofPred_eq]
  constructor
  · rintro (h | ⟨γ, hγ, p, hp, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨γ, hγ, _, isSubst_substOf hp, rfl⟩
  · rintro (h | ⟨γ, hγ, ρ, hρ, rfl⟩)
    · exact Or.inl h
    · obtain ⟨hp, he⟩ := substOf_of_isSubst hρ
      exact Or.inr ⟨γ, hγ, _, hp, by rw [he]⟩

/-- `phi3 φ` is an output of Step 3 for the output `l2 φ` of Step 2. -/
theorem constOutput [DecidableEq κ] (φ : Formula ν κ) :
    ConstOutput (Formula.bigAnd (l2 φ)) (phi3 φ) := by
  refine ⟨_, elim_elimF _ (terms_l2 φ), _ :: addedList (constList φ), fun σ => ?_, rfl⟩
  have hcs : ∀ c, c ∈ constList φ ↔ c ∈ (Formula.bigAnd (l2 φ)).consts := fun c => by
    rw [consts_arityOutput φ _ (arityOutput φ), mem_constList]
  simp only [List.mem_cons, Set.mem_ofPred_eq, mem_addedList _ _ hcs]

/-- `outF φ r` is an output of Steps 1 to 3 for the guess `r`. -/
theorem runOutput (φ : Formula ℕ ℕ) (r : ℕ → ℕ) : RunOutput φ r (outF φ r) :=
  ⟨_, _, fnum, arityOutput _, constOutput _, fnum_injective, rfl⟩

/-- Steps 1 to 3 and the numbering as a nondeterministic procedure on codes. -/
theorem exists_procedure : ∃ T : Procedure, ∀ φ : Formula ℕ ℕ,
    (∀ y, T.IsRun (code φ) y → ∃ (r : ℕ → ℕ) (ψ : Formula ℕ ℕ),
      IsGuess φ r ∧ RunOutput φ r ψ ∧ T.output (code φ) y = code ψ) ∧
    (∀ r : ℕ → ℕ, IsGuess φ r → ∃ (y : Word) (ψ : Formula ℕ ℕ),
      T.IsRun (code φ) y ∧ RunOutput φ r ψ ∧ T.output (code φ) y = code ψ) := by
  refine ⟨procedureOf runF pt_runF bnd, fun φ => ⟨fun y _ => ?_, fun r hr => ?_⟩⟩
  · exact ⟨guessOf (tokens φ) (dec y), outF φ _, guessOf_isGuess φ _, runOutput φ _,
      by rw [procedureOf_output, runF_code]⟩
  · refine ⟨(tableT φ r).flatMap Token.bits, outF φ r, ?_, runOutput φ r, ?_⟩
    · rw [procedureOf_isRun]
      exact run_table φ r hr
    · rw [procedureOf_output]
      exact runF_table φ r hr

end CountingSignatures

/-- Paper: "We run only Steps 1--3."
With it, what the paper says of these steps in the proof of Fact 2.1: "four steps follow, each
in polynomial time; only the first of them is nondeterministic". The statement also contains
that the output exists: the conjunction of Step 2 is finite, as `|Γ⁺| ≤ |φ| · (|C| + 2)²`, and
the replacements of Step 3 can be carried out to the end, as "an atom with a constant lacks at
least one of the variables". The procedure has to write one explicit output, so these are
shown for that output here. This is why the step cites neither the bound nor the statement
`Lax238815.ConstantElimination.elim_exists`, which gives only that some outcome exists.
Paper uses: none -/
theorem CountingSignatures.step1 (O : Set OrdSym) :
    ∃ T : Procedure, ∀ φ : Formula ℕ ℕ, φ ∈ (C2 O : Set (Formula ℕ ℕ)) →
      (∀ y, T.IsRun (code φ) y → ∃ (r : ℕ → ℕ) (ψ : Formula ℕ ℕ),
        IsGuess φ r ∧ CountingSignatures.RunOutput φ r ψ ∧ T.output (code φ) y = code ψ) ∧
      (∀ r : ℕ → ℕ, IsGuess φ r → ∃ (y : Word) (ψ : Formula ℕ ℕ),
        T.IsRun (code φ) y ∧ CountingSignatures.RunOutput φ r ψ ∧
          T.output (code φ) y = code ψ) := by
  obtain ⟨T, hT⟩ := CountingSignatures.exists_procedure
  exact ⟨T, fun φ _ => hT φ⟩

/-- Paper: "Step 1 does not depend on the quantifiers."
Paper uses: Lax238815.EqualConstants.equal_constants -/
theorem CountingSignatures.step2 (O : Set OrdSym) (φ : Formula ν κ)
    (hφ : φ ∈ (C2 O : Set (Formula ν κ))) :
    ∀ (A : Type) [Finite A], 1 ≤ Nat.card A →
      (ModelOn O A φ ↔ ∃ r : κ → κ, IsGuess φ r ∧ DistinctModelOn O A (ren r φ)) := by
  intro A _ hA
  have h := equal_constants O φ hφ A hA
  exact h.trans ⟨fun ⟨r, hr⟩ => ⟨r.1, r.2, hr⟩, fun ⟨r, hr, h⟩ => ⟨⟨r, hr⟩, h⟩⟩

/-- Paper: "Steps 2 and 3 only replace atoms, and the structures that we construct there
preserve the domain and the truth value of every atom under every assignment. Thus the
induction on subformulae also goes through counting quantifiers." Here for Step 2.
Paper uses: Lax238815.ArityFaithful.arity_faithful -/
theorem CountingSignatures.step3 (O : Set OrdSym) (φ : Formula ν κ)
    (hφ : φ ∈ (C2 O : Set (Formula ν κ))) (φ₂ : Formula (ν ⊕ Atom ν κ) κ)
    (h₂ : CountingSignatures.ArityOutput φ φ₂) :
    ∀ (A : Type) [Finite A], 1 ≤ Nat.card A →
      (DistinctModelOn O A φ ↔ DistinctModelOn O A φ₂) := by
  intro A _ hA
  have hconsts := CountingSignatures.consts_arityOutput φ φ₂ h₂
  obtain ⟨l, hl, rfl⟩ := h₂
  refine (Lax238815.ArityFaithful.arity_faithful O φ hφ A hA).trans ?_
  constructor
  · rintro ⟨_, 𝔅, h𝔅⟩
    refine ⟨𝔅, h𝔅.ordered, (FormulaFacts.models_bigAnd 𝔅 l).2 fun σ hσ => ?_, ?_⟩
    · rcases (hl σ).1 hσ with rfl | ⟨γ, hγ, ρ, hρ, rfl⟩
      · exact h𝔅.hat
      · exact h𝔅.heart γ hγ ρ hρ
    · rw [hconsts]; exact h𝔅.distinct
  · rintro ⟨𝔅, hord, hmod, hdist⟩
    have hall := (FormulaFacts.models_bigAnd 𝔅 l).1 hmod
    refine ⟨(), 𝔅, hord, ?_, hall _ ((hl _).2 (Or.inl rfl)),
      fun γ hγ ρ hρ => hall _ ((hl _).2 (Or.inr ⟨γ, hγ, ρ, hρ, rfl⟩))⟩
    rw [hconsts] at hdist; exact hdist

/-- Paper: "Steps 2 and 3 only replace atoms, and the structures that we construct there
preserve the domain and the truth value of every atom under every assignment. Thus the
induction on subformulae also goes through counting quantifiers." Here for Step 3.
Paper uses: Lax238815.ConstantElimination.constant_elimination -/
theorem CountingSignatures.step4 [DecidableEq κ] (O : Set OrdSym) (φ₂ : Formula ν κ)
    (hφ₂ : φ₂ ∈ (C2 O : Set (Formula ν κ))) (har : ∀ p ∈ φ₂.preds, p.2 = 1 ∨ p.2 = 2)
    (φ₃ : Formula (ν ⊕ κ) κ) (h₃ : CountingSignatures.ConstOutput φ₂ φ₃) :
    ∀ (A : Type) [Finite A], 1 ≤ Nat.card A →
      (DistinctModelOn O A φ₂ ↔ ModelOn O A φ₃) := by
  intro A _ hA
  obtain ⟨φ', helim, l, hl, rfl⟩ := h₃
  refine (constant_elimination O φ₂ hφ₂ har φ' helim A hA).trans ?_
  constructor
  · rintro ⟨_, 𝔅, hord, hmod, hadd⟩
    refine ⟨𝔅, hord, (FormulaFacts.models_bigAnd 𝔅 l).2 fun σ hσ => ?_⟩
    rcases (hl σ).1 hσ with rfl | hσ'
    · exact hmod
    · exact hadd σ hσ'
  · rintro ⟨𝔅, hord, hmod⟩
    have hall := (FormulaFacts.models_bigAnd 𝔅 l).1 hmod
    exact ⟨(), 𝔅, hord, hall φ' ((hl φ').2 (Or.inl rfl)),
      fun σ hσ => hall σ ((hl σ).2 (Or.inr hσ))⟩

/-- Not in the paper: the output of Step 1 is again a sentence of `C²[O]`, since replacing
constants by constants changes neither the free variables nor the distinguished symbols.
Paper uses: none -/
theorem CountingSignatures.ren_mem (O : Set OrdSym) (φ : Formula ν κ)
    (hφ : φ ∈ (C2 O : Set (Formula ν κ))) (r : κ → κ) :
    ren r φ ∈ (C2 O : Set (Formula ν κ)) := by
  constructor
  · rw [Formula.IsSentence, FormulaFacts.freeVars_ren]
    exact hφ.1
  · rintro o ⟨s, t, hst⟩
    obtain ⟨a, ha, hab⟩ := (FormulaFacts.mem_atoms_ren r φ _).1 hst
    cases a with
    | eq s' t' => simp [renAtom] at hab
    | ord o' s' t' =>
        simp only [renAtom, Atom.ord.injEq] at hab
        exact hφ.2 ⟨s', t', hab.1 ▸ ha⟩
    | rel R ts => simp [renAtom] at hab

/-- Not in the paper: this proof does not repeat what Step 3 starts from. The output of
Step 2 is a sentence of `C²[O]`, and, as the paper says at Step 3, "Now every predicate has
arity 1 or 2".
Paper uses: Lax238815.ConstantElimination.now_arity -/
theorem CountingSignatures.arity_now (O : Set OrdSym) (φ : Formula ν κ)
    (hφ : φ ∈ (C2 O : Set (Formula ν κ))) (φ₂ : Formula (ν ⊕ Atom ν κ) κ)
    (h₂ : CountingSignatures.ArityOutput φ φ₂) :
    φ₂ ∈ (C2 O : Set (Formula (ν ⊕ Atom ν κ) κ)) ∧ ∀ p ∈ φ₂.preds, p.2 = 1 ∨ p.2 = 2 := by
  obtain ⟨l, hl, rfl⟩ := h₂
  constructor
  · refine FormulaFacts.bigAnd_mem_C2 O l fun σ hσ => ?_
    rcases (hl σ).1 hσ with rfl | ⟨γ, _, ρ, _, rfl⟩
    · refine ⟨CountingSignatures.isSentence_all_all _, ?_⟩
      rintro o ⟨s, t, hst⟩
      simp only [Formula.atoms] at hst
      obtain ⟨a, ha, hba⟩ := (FormulaFacts.mem_atoms_hat φ _).1 hst
      rcases FormulaFacts.atoms_hatAtom a _ hba with ⟨s', t', _, h⟩ | ⟨o', s', t', rfl, h⟩ |
        ⟨R, ts, _, _, h⟩ | ⟨R, ts, _, _, h⟩
      · cases h
      · cases h
        exact hφ.2 ⟨s, t, ha⟩
      · cases h
      · cases h
    · refine ⟨CountingSignatures.isSentence_all_all _, ?_⟩
      rintro o ⟨s, t, hst⟩
      rw [StepsOnTokens.atoms_heart] at hst
      rcases hst with h | h <;> cases h
  · rintro p ⟨ts, hts, hlen⟩
    obtain ⟨σ, hσ, ha⟩ := (FormulaFacts.mem_atoms_bigAnd l _).1 hts
    rcases (hl σ).1 hσ with rfl | ⟨γ, _, ρ, _, rfl⟩
    · exact (now_arity φ).1 p ⟨ts, by simpa only [Formula.atoms] using ha, hlen⟩
    · exact (now_arity φ).2 γ ρ p ⟨ts, ha, hlen⟩

/-- Not in the paper: this proof does not say why the output has the form that the
statement asks for. After Step 3, as the paper says at Step 4, "We are left with a sentence
without constants whose predicates have arity 1 or 2", and numbering the predicate names
keeps this form.
Paper uses: Lax238815.QuantifierElimination.left_with -/
theorem CountingSignatures.output_form (O : Set OrdSym) (φ₂ : Formula ν ℕ)
    (hφ₂ : φ₂ ∈ (C2 O : Set (Formula ν ℕ))) (har : ∀ p ∈ φ₂.preds, p.2 = 1 ∨ p.2 = 2)
    (φ₃ : Formula (ν ⊕ ℕ) ℕ) (h₃ : CountingSignatures.ConstOutput φ₂ φ₃) (f : ν ⊕ ℕ → ℕ) :
    number f id φ₃ ∈ (C2 O : Set (Formula ℕ ℕ)) ∧ (number f id φ₃).UnaryBinary := by
  obtain ⟨φ', helim, l, hl, rfl⟩ := h₃
  have hleft : ∀ σ ∈ l, σ ∈ (C2 O : Set (Formula (ν ⊕ ℕ) ℕ)) ∧ σ.UnaryBinary := fun σ hσ =>
    let h := Lax238815.QuantifierElimination.left_with O φ₂ hφ₂ har φ' helim σ ((hl σ).1 hσ)
    ⟨h.1, h.2.1⟩
  refine CountingSignatures.number_form O f _
    (FormulaFacts.bigAnd_mem_C2 O l fun σ hσ => (hleft σ hσ).1) ⟨?_, ?_⟩
  · refine Set.eq_empty_iff_forall_notMem.2 fun c hc => ?_
    obtain ⟨b, hb, hcb⟩ := hc
    obtain ⟨σ, hσ, hbσ⟩ := (FormulaFacts.mem_atoms_bigAnd l b).1 hb
    have : c ∈ σ.consts := ⟨b, hbσ, hcb⟩
    rw [(hleft σ hσ).2.1] at this
    exact this
  · rintro p ⟨ts, hts, hlen⟩
    obtain ⟨σ, hσ, hbσ⟩ := (FormulaFacts.mem_atoms_bigAnd l _).1 hts
    exact (hleft σ hσ).2.2 p ⟨ts, hbσ, hlen⟩

/-- Not in the paper: the code of a sentence needs numbers as predicate names, and numbering
the names by an injective map changes the models only by renaming their predicates.
Paper uses: none -/
theorem CountingSignatures.number_modelOn (O : Set OrdSym) (f : ν → ℕ)
    (hf : Function.Injective f) (φ : Formula ν ℕ) (A : Type) :
    ModelOn O A φ ↔ ModelOn O A (number f id φ) := by
  constructor
  · rintro ⟨𝔄, hord, hmod⟩
    refine ⟨⟨fun n as => ∃ P, f P = n ∧ 𝔄.rel P as, 𝔄.const, 𝔄.ord⟩, hord, fun g => ?_⟩
    refine (FormulaFacts.sat_number f 𝔄 _ rfl rfl φ (fun P _ _ as => ?_) g).2 (hmod g)
    exact ⟨fun ⟨Q, hQ, h⟩ => hf hQ ▸ h, fun h => ⟨P, rfl, h⟩⟩
  · rintro ⟨𝔅, hord, hmod⟩
    refine ⟨⟨fun P as => 𝔅.rel (f P) as, 𝔅.const, 𝔅.ord⟩, hord, fun g => ?_⟩
    exact (FormulaFacts.sat_number f _ 𝔅 rfl rfl φ (fun _ _ _ _ => Iff.rfl) g).1 (hmod g)

/--
---
conclusion: Lax238815.CountingSignatures.counting_signatures
assumptions:
  - Lax238815.EqualConstants.equal_constants
  - Lax238815.ArityFaithful.arity_faithful
  - Lax238815.ConstantElimination.constant_elimination
  - Lax238815.ConstantElimination.now_arity
  - Lax238815.QuantifierElimination.left_with
---
The procedure runs Steps 1 to 3 of the reduction to Scott normal form. Each of the three
steps is faithful for sentences with counting quantifiers, on every finite domain with at
least one element, so `φ` has a finite ordered model if and only if the output of some run
has one.
-/
theorem CountingSignatures (O : Set OrdSym) (_hO : O.Finite) :
    ∃ T : Procedure,
      ∀ φ : Formula ℕ ℕ, φ ∈ (C2 O : Set (Formula ℕ ℕ)) →
        (∀ y, T.IsRun (code φ) y →
          ∃ ψ : Formula ℕ ℕ, T.output (code φ) y = code ψ ∧
            ψ ∈ (C2 O : Set (Formula ℕ ℕ)) ∧ ψ.UnaryBinary) ∧
        (FinSat O φ ↔
          ∃ (y : Word) (ψ : Formula ℕ ℕ),
            T.IsRun (code φ) y ∧ T.output (code φ) y = code ψ ∧ FinSat O ψ) := by
  -- paper: "We run only Steps 1--3."
  obtain ⟨T, h1⟩ := Lax238815Proofs.CountingSignatures.step1 O
  refine ⟨T, fun φ hφ => ?_⟩
  obtain ⟨h1a, h1b⟩ := h1 φ hφ
  -- paper: "Step 1 does not depend on the quantifiers."
  have h2 : ∀ (A : Type) [Finite A], 1 ≤ Nat.card A →
      (ModelOn O A φ ↔ ∃ r : ℕ → ℕ, IsGuess φ r ∧ DistinctModelOn O A (ren r φ)) :=
    Lax238815Proofs.CountingSignatures.step2 O φ hφ
  -- not in the paper: the output of Step 1 is a sentence of C²[O]
  have hcur1 : ∀ r : ℕ → ℕ, ren r φ ∈ (C2 O : Set (Formula ℕ ℕ)) :=
    fun r => Lax238815Proofs.CountingSignatures.ren_mem O φ hφ r
  -- not in the paper: the output of Step 2 is a sentence of C²[O] whose predicates have
  -- arity 1 or 2, which is what Step 3 starts from
  have hcur2 : ∀ (r : ℕ → ℕ) (φ₂ : Formula (ℕ ⊕ Atom ℕ ℕ) ℕ),
      Lax238815Proofs.CountingSignatures.ArityOutput (ren r φ) φ₂ →
        φ₂ ∈ (C2 O : Set (Formula (ℕ ⊕ Atom ℕ ℕ) ℕ)) ∧ ∀ p ∈ φ₂.preds, p.2 = 1 ∨ p.2 = 2 :=
    fun r φ₂ h₂ => Lax238815Proofs.CountingSignatures.arity_now O (ren r φ) (hcur1 r) φ₂ h₂
  -- paper: "Steps 2 and 3 only replace atoms, and the structures that we construct there
  -- preserve the domain and the truth value of every atom under every assignment. Thus the
  -- induction on subformulae also goes through counting quantifiers."
  -- Step 2:
  have h3 : ∀ (r : ℕ → ℕ) (φ₂ : Formula (ℕ ⊕ Atom ℕ ℕ) ℕ),
      Lax238815Proofs.CountingSignatures.ArityOutput (ren r φ) φ₂ →
        ∀ (A : Type) [Finite A], 1 ≤ Nat.card A →
          (DistinctModelOn O A (ren r φ) ↔ DistinctModelOn O A φ₂) :=
    fun r φ₂ h₂ => Lax238815Proofs.CountingSignatures.step3 O (ren r φ) (hcur1 r) φ₂ h₂
  -- Step 3:
  have h4 : ∀ (r : ℕ → ℕ) (φ₂ : Formula (ℕ ⊕ Atom ℕ ℕ) ℕ)
      (φ₃ : Formula ((ℕ ⊕ Atom ℕ ℕ) ⊕ ℕ) ℕ),
      Lax238815Proofs.CountingSignatures.ArityOutput (ren r φ) φ₂ →
        Lax238815Proofs.CountingSignatures.ConstOutput φ₂ φ₃ →
          ∀ (A : Type) [Finite A], 1 ≤ Nat.card A →
            (DistinctModelOn O A φ₂ ↔ ModelOn O A φ₃) :=
    fun r φ₂ φ₃ h₂ h₃ => Lax238815Proofs.CountingSignatures.step4 O φ₂ (hcur2 r φ₂ h₂).1
      (hcur2 r φ₂ h₂).2 φ₃ h₃
  -- not in the paper: the predicate names of the output are numbered, as its code needs
  have hnum : ∀ (φ₃ : Formula ((ℕ ⊕ Atom ℕ ℕ) ⊕ ℕ) ℕ) (f : (ℕ ⊕ Atom ℕ ℕ) ⊕ ℕ → ℕ),
      Function.Injective f → ∀ A : Type, (ModelOn O A φ₃ ↔ ModelOn O A (number f id φ₃)) :=
    fun φ₃ f hf A => Lax238815Proofs.CountingSignatures.number_modelOn O f hf φ₃ A
  -- paper: "None of the three steps needs a second element in the domain, so one-element
  -- models require no separate treatment."
  -- Steps 2 and 3 here; for Step 1 it is `h2`, applied below at `Nat.card_pos`.
  have h5 : ∀ (r : ℕ → ℕ) (ψ : Formula ℕ ℕ),
      Lax238815Proofs.CountingSignatures.RunOutput φ r ψ →
        ∀ (A : Type) [Finite A] [Nonempty A],
          (DistinctModelOn O A (ren r φ) ↔ ModelOn O A ψ) := by
    intro r ψ hψ A _ _
    obtain ⟨φ₂, φ₃, f, h₂, h₃, hf, rfl⟩ := hψ
    have hA : 1 ≤ Nat.card A := Nat.card_pos
    exact ((h3 r φ₂ h₂ A hA).trans (h4 r φ₂ φ₃ h₂ h₃ A hA)).trans (hnum φ₃ f hf A)
  -- not in the paper: every output is a sentence of C²[O] without constants whose
  -- predicates have arity 1 or 2
  have hform : ∀ (r : ℕ → ℕ) (ψ : Formula ℕ ℕ),
      Lax238815Proofs.CountingSignatures.RunOutput φ r ψ →
        ψ ∈ (C2 O : Set (Formula ℕ ℕ)) ∧ ψ.UnaryBinary := by
    intro r ψ hψ
    obtain ⟨φ₂, φ₃, f, h₂, h₃, _, rfl⟩ := hψ
    exact Lax238815Proofs.CountingSignatures.output_form O φ₂ (hcur2 r φ₂ h₂).1
      (hcur2 r φ₂ h₂).2 φ₃ h₃ f
  refine ⟨fun y hy => ?_, ⟨fun hsat => ?_, fun hrun => ?_⟩⟩
  · -- every run outputs a sentence of the stated form
    obtain ⟨r, ψ, _, hψ, hout⟩ := h1a y hy
    exact ⟨ψ, hout, hform r ψ hψ⟩
  · -- a finite ordered model of `φ` gives a run whose output has one
    obtain ⟨A, hfin, hne, 𝔄, hord, hmod⟩ := hsat
    obtain ⟨r, hr, hdist⟩ := (h2 A Nat.card_pos).1 ⟨𝔄, hord, hmod⟩
    obtain ⟨y, ψ, hy, hψ, hout⟩ := h1b r hr
    obtain ⟨𝔅, h𝔅⟩ := (h5 r ψ hψ A).1 hdist
    exact ⟨y, ψ, hy, hout, A, hfin, hne, 𝔅, h𝔅⟩
  · -- a finite ordered model of the output of a run gives one of `φ`
    obtain ⟨y, ψ, hy, hout, A, hfin, hne, 𝔅, h𝔅⟩ := hrun
    obtain ⟨r, ψ', hr, hψ', hout'⟩ := h1a y hy
    -- not in the paper: a word is the code of at most one sentence
    have hcode : ψ' = ψ := Lax238815Proofs.CodeFacts.code_injective (hout'.symm.trans hout)
    rw [hcode] at hψ'
    obtain ⟨𝔄, h𝔄⟩ := (h2 A Nat.card_pos).2 ⟨r, hr, (h5 r ψ hψ' A).2 ⟨𝔅, h𝔅⟩⟩
    exact ⟨A, hfin, hne, 𝔄, h𝔄⟩

/-- Paper: "For the second part, [...] all the runs". The runs are those of the
procedure of the first part of the corollary, for the linear order `⪯₁` and its successor
`S₁`; that the sentence rests on the first part is a reading, the sentence cites nothing.
Paper uses: Lax238815.CountingSignatures.counting_signatures -/
theorem CountingSignatures.step6 :
    ∃ T : Procedure,
      ∀ φ : Formula ℕ ℕ, φ ∈ (C2 {OrdSym.le 1, OrdSym.succ 1} : Set (Formula ℕ ℕ)) →
        (∀ y, T.IsRun (code φ) y →
          ∃ ψ : Formula ℕ ℕ, T.output (code φ) y = code ψ ∧
            ψ ∈ (C2 {OrdSym.le 1, OrdSym.succ 1} : Set (Formula ℕ ℕ)) ∧ ψ.UnaryBinary) ∧
        (FinSat {OrdSym.le 1, OrdSym.succ 1} φ ↔
          ∃ (y : Word) (ψ : Formula ℕ ℕ),
            T.IsRun (code φ) y ∧ T.output (code φ) y = code ψ ∧
              FinSat {OrdSym.le 1, OrdSym.succ 1} ψ) := by
  exact Lax238815.CountingSignatures.counting_signatures {OrdSym.le 1, OrdSym.succ 1}
    (Set.toFinite _)

/-- Paper: "we go through all the runs and test each output, which is possible by a theorem
of Charatonik and Witkowski."
Paper uses: Lax238815.CountingOrderSuccessor.counting_order_successor -/
theorem CountingSignatures.step7 (T : Procedure)
    (hT : ∀ φ : Formula ℕ ℕ,
      φ ∈ (C2 {OrdSym.le 1, OrdSym.succ 1} : Set (Formula ℕ ℕ)) →
        (∀ y, T.IsRun (code φ) y →
          ∃ ψ : Formula ℕ ℕ, T.output (code φ) y = code ψ ∧
            ψ ∈ (C2 {OrdSym.le 1, OrdSym.succ 1} : Set (Formula ℕ ℕ)) ∧ ψ.UnaryBinary) ∧
        (FinSat {OrdSym.le 1, OrdSym.succ 1} φ ↔
          ∃ (y : Word) (ψ : Formula ℕ ℕ),
            T.IsRun (code φ) y ∧ T.output (code φ) y = code ψ ∧
              FinSat {OrdSym.le 1, OrdSym.succ 1} ψ)) :
    DecidableSet {φ : Formula ℕ ℕ |
      φ ∈ (C2 {OrdSym.le 1, OrdSym.succ 1} : Set (Formula ℕ ℕ)) ∧
        FinSat {OrdSym.le 1, OrdSym.succ 1} φ} := by
  refine Lax238815Proofs.CodeFacts.decidableSet_sep_of_exists_run T
    (Lax238815Proofs.CodeFacts.decidableSet_C2 (Set.toFinite _))
    Lax238815.CountingOrderSuccessor.counting_order_successor fun φ hφ => ?_
  obtain ⟨ha, hb⟩ := hT φ hφ
  refine hb.trans ⟨?_, ?_⟩
  · rintro ⟨y, ψ, hy, hout, hsat⟩
    obtain ⟨ψ', hout', hC, hU⟩ := ha y hy
    obtain rfl : ψ' = ψ := Lax238815Proofs.CodeFacts.code_injective (hout'.symm.trans hout)
    exact ⟨y, ψ', hy, hout, hC, hU, hsat⟩
  · rintro ⟨y, ψ, hy, hout, _, _, hsat⟩
    exact ⟨y, ψ, hy, hout, hsat⟩

/--
---
conclusion: Lax238815.CountingSignatures.counting_finsat_decidable
assumptions:
  - Lax238815.CountingSignatures.counting_signatures
  - Lax238815.CountingOrderSuccessor.counting_order_successor
---
The procedure of the first part, for the linear order `⪯₁` and its successor `S₁`, outputs
sentences without constants whose predicates have arity `1` or `2`. All its runs are tried,
and each output is tested by the theorem of Charatonik and Witkowski.
-/
theorem CountingSignatures.counting_finsat_decidable :
    DecidableSet {φ : Formula ℕ ℕ |
      φ ∈ (C2 {OrdSym.le 1, OrdSym.succ 1} : Set (Formula ℕ ℕ)) ∧
        FinSat {OrdSym.le 1, OrdSym.succ 1} φ} := by
  -- paper: "For the second part, we go through all the runs and test each output, which is
  -- possible by a theorem of Charatonik and Witkowski."
  -- the procedure of the first part, whose runs are meant:
  obtain ⟨T, hT⟩ := Lax238815Proofs.CountingSignatures.step6
  -- going through all its runs, and the test of each output:
  exact Lax238815Proofs.CountingSignatures.step7 T hT

end Lax238815Proofs
