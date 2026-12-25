import Lax238815.ForcedSuccessor
import Lax238815.OneOrderOneSucc
import Lax238815.TwoVariableHardness
import Lax238815Proofs.CodeFacts
import Lax238815Proofs.FormulaFacts
import Lax238815Proofs.InvarianceReduction
import Lax238815Proofs.NexptimeClosure
import Lax238815Proofs.OrdRenaming
import Lax238815Proofs.PolyTimeClosure
import Lax238815Proofs.PolyTimeIteration
import Lax238815Proofs.SymbolFilters
import Lax238815Proofs.TimeBridge
import Lax238815Proofs.TimeToTiling

set_option linter.unusedVariables.analyzeTactics true

/-!
# An axiom that forces the foreign successor to be the successor of the order

In a finite structure that is ordered with respect to `{⪯₁, S₂}`, the axiom
`∀x∀y (S₂(x, y) → x ⪯₁ y)` forces `S₂` to be the successor relation of `⪯₁`; as a
consequence, the theorem on one order and one foreign successor reproves
`NExpTime`-completeness of `FO²[{⪯, S}]`. The paper states this without proof.
The evident argument: finite satisfiability of `FO²[{⪯, S}]` reduces to finite satisfiability
of `FO²[{⪯₁, S₂}]` (write `S₂` for `S` and add the axiom), and the theorem on one order and
one foreign successor gives membership in `NExpTime`. Not in the paper: hardness is inherited
from `FO²`, as the paper says for the theorem on one order and one foreign successor.
-/

namespace Lax238815Proofs

open Lax434930.PolynomialTime
open Lax238815.Syntax Lax238815.Semantics Lax238815.OrderedStructures
open Lax238815.FixedWitnesses Lax238815.ForcedSuccessor
open Lax238815.DecisionProblems Lax238815.PolynomialTime Lax238815.SentenceCodes
open Lax238815.BoundedTiling
open Lax238815Proofs.CodeFacts Lax238815Proofs.PolyTimeClosure
open Lax238815Proofs.PolyTimeIteration

/-! ### The axiom and finite linear orders -/

/-- The axiom holds exactly if every step of `S₂` goes up in `⪯₁`. -/
theorem ForcedSuccessor.models_succAxiom_iff {ν κ A : Type} (𝔄 : Struct ν κ A) :
    𝔄.Models (succAxiom : Formula ν κ) ↔
      ∀ a b, 𝔄.ord (.succ 2) a b → 𝔄.ord (.le 1) a b := by
  constructor
  · intro h a b hab
    have h' := h (fun _ => a) a b
    simp only [Formula.imp, Formula.succ, Formula.le, Struct.Sat, Struct.HoldsAtom, Struct.val,
      Term.x, Term.y] at h'
    rcases h' with h' | h'
    · exact absurd (by simpa using hab) h'
    · simpa using h'
  · intro h g a b
    simp only [Formula.imp, Formula.succ, Formula.le, Struct.Sat, Struct.HoldsAtom, Struct.val,
      Term.x, Term.y]
    by_cases hab : 𝔄.ord (.succ 2) a b
    · exact Or.inr (by simpa using h a b hab)
    · exact Or.inl (by simpa using hab)

/-- In a finite linear order, a reflexive and transitive relation that contains the successor
relation contains the order. -/
theorem ForcedSuccessor.le_of_succOf {A : Type} [Finite A] {le R : A → A → Prop}
    (hle : IsLinOrd le) (hrefl : ∀ a, R a a) (htrans : ∀ a b c, R a b → R b c → R a c)
    (hstep : ∀ a b, succOf le a b → R a b) : ∀ a b, le a b → R a b := by
  intro a b
  induction h : ({x | le a x ∧ le x b} : Set A).ncard using Nat.strong_induction_on
    generalizing a b with
  | _ n ih =>
    intro hab
    by_cases hba : le b a
    · rw [hle.antisymm a b hab hba]
      exact hrefl b
    · by_cases hs : succOf le a b
      · exact hstep a b hs
      · have hc : ∃ c, strict le a c ∧ strict le c b := by
          by_contra hc
          exact hs ⟨⟨hab, hba⟩, hc⟩
        obtain ⟨c, hac, hcb⟩ := hc
        have h1 : ({x | le a x ∧ le x c} : Set A).ncard < n := by
          rw [← h]
          refine Set.ncard_lt_ncard ⟨fun x hx => ⟨hx.1, hle.trans x c b hx.2 hcb.1⟩, fun hsub => ?_⟩
          exact hcb.2 (hsub ⟨hab, hle.refl b⟩).2
        have h2 : ({x | le c x ∧ le x b} : Set A).ncard < n := by
          rw [← h]
          refine Set.ncard_lt_ncard ⟨fun x hx => ⟨hle.trans a c x hac.1 hx.1, hx.2⟩, fun hsub => ?_⟩
          exact hac.2 (hsub ⟨hle.refl a, hab⟩).1
        exact htrans a c b (ih _ h1 a c rfl hac.1) (ih _ h2 c b rfl hcb.1)

/-- In a finite structure ordered with respect to `{⪯₁, S₂}` that satisfies the axiom, the
relation `S₂` is the successor relation of `⪯₁`.

Paper: "Finally, note that the axiom
$\forall{\varx}\forall{\vary}\,(\pS_2(\varx,\vary) \to \varx \lesseq_1 \vary)$
forces $\pS_2$ to be the successor of~$\lesseq_1$."
Paper uses: none -/
theorem ForcedSuccessor.step1 {ν κ A : Type} [Finite A] [Nonempty A] (𝔄 : Struct ν κ A)
    (hord : Ordered O 𝔄) (hax : 𝔄.Models (succAxiom : Formula ν κ)) :
    𝔄.ord (.succ 2) = succOf (𝔄.ord (.le 1)) := by
  have h1 : IsLinOrd (𝔄.ord (.le 1)) := hord.1 1 (by simp [O])
  obtain ⟨le₂, hlin, hS, -⟩ := hord.2 2 (by simp [O])
  have hstep : ∀ a b, succOf le₂ a b → 𝔄.ord (.le 1) a b := by
    rw [← hS]
    exact (ForcedSuccessor.models_succAxiom_iff 𝔄).1 hax
  have hsub : ∀ a b, le₂ a b → 𝔄.ord (.le 1) a b :=
    ForcedSuccessor.le_of_succOf hlin h1.refl h1.trans hstep
  have heq : le₂ = 𝔄.ord (.le 1) := by
    funext a b
    refine propext ⟨hsub a b, fun hab => ?_⟩
    rcases hlin.total a b with h | h
    · exact h
    · rw [h1.antisymm a b hab (hsub b a h)]
      exact hlin.refl b
  rw [hS, heq]

/--
---
conclusion: Lax238815.ForcedSuccessor.forced_successor
---
The paper states this without proof. The evident argument: the relation `S₂` is the successor
relation of a linear order `⪯₂` on the finite domain; by the axiom every step of `S₂` goes up
in `⪯₁`, so `⪯₂` is contained in `⪯₁`, and two linear orders one of which contains the other
are equal.
-/
theorem ForcedSuccessor.forced_successor {ν κ A : Type} [Finite A] [Nonempty A]
    (𝔄 : Struct ν κ A) :
    Ordered O 𝔄 → 𝔄.Models (succAxiom : Formula ν κ) →
      𝔄.ord (.succ 2) = succOf (𝔄.ord (.le 1)) := by
  intro hord hax
  -- paper: "Finally, note that the axiom ∀x∀y (S₂(x, y) → x ⪯₁ y) forces S₂ to be the
  -- successor of ⪯₁."
  exact Lax238815Proofs.ForcedSuccessor.step1 𝔄 hord hax

/-! ### The two translations of sentences -/

/-- The axiom is a sentence of `FO²[{⪯₁, S₂}]`. -/
theorem ForcedSuccessor.succAxiom_mem {ν κ : Type} :
    (succAxiom : Formula ν κ) ∈ (FO2 {OrdSym.le 1, OrdSym.succ 2} : Set (Formula ν κ)) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · ext v
    cases v <;>
      simp [succAxiom, Formula.imp, Formula.succ, Formula.le, Formula.freeVars, Atom.vars,
        Atom.terms, Term.vars, Term.x, Term.y]
  · rintro o ⟨s, t, h⟩
    simp only [succAxiom, Formula.imp, Formula.succ, Formula.le, Formula.atoms,
      Set.mem_union, Set.mem_singleton_iff, Atom.ord.injEq] at h
    rcases h with h | h
    · exact Or.inr h.1
    · exact Or.inl h.1
  · simp [succAxiom, Formula.imp, Formula.succ, Formula.le, Formula.CountingFree]

open OrdRenaming in
/-- From `FO²[{⪯, S}]` to `FO²[{⪯₁, S₂}]`: a sentence of `FO²[{⪯₁, S₁}]` with a finite
ordered model gives, with `S₂` written for `S₁` and the axiom added, a sentence of
`FO²[{⪯₁, S₂}]` with a finite ordered model. -/
theorem ForcedSuccessor.translate_mem {φ : Formula ℕ ℕ}
    (hφ : φ ∈ (FO2 {OrdSym.le 1, OrdSym.succ 1} : Set (Formula ℕ ℕ)))
    (hsat : FinSat {OrdSym.le 1, OrdSym.succ 1} φ) :
    Formula.and succAxiom (ren (up false true) φ) ∈
        (FO2 {OrdSym.le 1, OrdSym.succ 2} : Set (Formula ℕ ℕ)) ∧
      FinSat {OrdSym.le 1, OrdSym.succ 2} (Formula.and succAxiom (ren (up false true) φ)) := by
  obtain ⟨⟨hsent, hsyms⟩, hcf⟩ := hφ
  obtain ⟨⟨hsent', hsyms'⟩, hcf'⟩ := succAxiom_mem (ν := ℕ) (κ := ℕ)
  refine ⟨⟨⟨?_, ?_⟩, hcf', (countingFree_ren _ _).2 hcf⟩, ?_⟩
  · change (succAxiom : Formula ℕ ℕ).freeVars ∪ (ren (up false true) φ).freeVars = ∅
    rw [freeVars_ren, hsent, hsent', Set.union_empty]
  · rintro o ⟨s, t, h | h⟩
    · exact hsyms' ⟨s, t, h⟩
    · have ho : o ∈ (ren (up false true) φ).ordSyms := ⟨s, t, h⟩
      rw [ordSyms_ren] at ho
      obtain ⟨o', ho', rfl⟩ := ho
      rcases hsyms ho' with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
  · obtain ⟨A, hfin, hne, 𝔄, hord, hmod⟩ := hsat
    have hlin : IsLinOrd (𝔄.ord (.le 1)) := hord.1 1 (Or.inl rfl)
    obtain ⟨le, -, hS, hle⟩ := hord.2 1 (Or.inr rfl)
    rw [hle (Or.inl rfl)] at hS
    let 𝔅 : Struct ℕ ℕ A :=
      { rel := 𝔄.rel, const := 𝔄.const, ord := fun o => 𝔄.ord (down false true o) }
    have h1 : 𝔅.ord (.le 1) = 𝔄.ord (.le 1) := rfl
    have h2 : 𝔅.ord (.succ 2) = 𝔄.ord (.succ 1) := rfl
    refine ⟨A, hfin, hne, 𝔅, ⟨fun i hi => ?_, fun i hi => ?_⟩, ?_⟩
    · have hi' : i = 1 := by simpa using hi
      rw [hi', h1]
      exact hlin
    · have hi' : i = 2 := by simpa using hi
      rw [hi']
      exact ⟨𝔄.ord (.le 1), hlin, h2.trans hS, fun h => absurd h (by simp)⟩
    · refine (FormulaFacts.models_and 𝔅 _ _).2
        ⟨(models_succAxiom_iff 𝔅).2 fun a b hab => ?_, fun g => ?_⟩
      · rw [h2, hS] at hab
        rw [h1]
        exact hab.1.1
      · refine (sat_ren 𝔄 𝔅 (up false true) rfl rfl φ (fun o _ => ?_) g).2 (hmod g)
        change 𝔄.ord (down false true (up false true o)) = 𝔄.ord o
        rw [down_up]

open OrdRenaming in
/-- From `FO²[{⪯₁, S₂}]` back to `FO²[{⪯, S}]`: if the conjunction of the axiom and a
sentence `χ` is a sentence of `FO²[{⪯₁, S₂}]` with a finite ordered model, then `χ` with
`S₁` written for `S₂` is a sentence of `FO²[{⪯₁, S₁}]` with a finite ordered model, since
the axiom forces `S₂` to be the successor of `⪯₁`. -/
theorem ForcedSuccessor.translate_back {χ : Formula ℕ ℕ}
    (hχ : Formula.and succAxiom χ ∈ (FO2 {OrdSym.le 1, OrdSym.succ 2} : Set (Formula ℕ ℕ)))
    (hsat : FinSat {OrdSym.le 1, OrdSym.succ 2} (Formula.and succAxiom χ)) :
    ren (down false true) χ ∈ (FO2 {OrdSym.le 1, OrdSym.succ 1} : Set (Formula ℕ ℕ)) ∧
      FinSat {OrdSym.le 1, OrdSym.succ 1} (ren (down false true) χ) := by
  obtain ⟨⟨hsent, hsyms⟩, -, hcf⟩ := hχ
  have hsyms' : χ.ordSyms ⊆ {OrdSym.le 1, OrdSym.succ 2} :=
    fun o ⟨s, t, h⟩ => hsyms ⟨s, t, Or.inr h⟩
  refine ⟨⟨⟨?_, ?_⟩, (countingFree_ren _ _).2 hcf⟩, ?_⟩
  · change (ren (down false true) χ).freeVars = ∅
    rw [freeVars_ren]
    exact (Set.union_empty_iff.1 hsent).2
  · rw [ordSyms_ren]
    rintro _ ⟨o, ho, rfl⟩
    rcases hsyms' ho with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · obtain ⟨A, hfin, hne, 𝔄, hord, hmod⟩ := hsat
    obtain ⟨hax, hmodχ⟩ := (FormulaFacts.models_and 𝔄 _ _).1 hmod
    have hlin : IsLinOrd (𝔄.ord (.le 1)) := hord.1 1 (Or.inl rfl)
    have hS : 𝔄.ord (.succ 2) = succOf (𝔄.ord (.le 1)) :=
      Lax238815.ForcedSuccessor.forced_successor 𝔄 hord hax
    let 𝔅 : Struct ℕ ℕ A :=
      { rel := 𝔄.rel, const := 𝔄.const, ord := fun o => 𝔄.ord (up false true o) }
    have h1 : 𝔅.ord (.le 1) = 𝔄.ord (.le 1) := rfl
    have h2 : 𝔅.ord (.succ 1) = 𝔄.ord (.succ 2) := rfl
    refine ⟨A, hfin, hne, 𝔅, ⟨fun i hi => ?_, fun i hi => ?_⟩, fun g => ?_⟩
    · have hi' : i = 1 := by simpa using hi
      rw [hi', h1]
      exact hlin
    · have hi' : i = 1 := by simpa using hi
      rw [hi']
      exact ⟨𝔄.ord (.le 1), hlin, h2.trans hS, fun _ => h1.symm⟩
    · refine (sat_ren 𝔄 𝔅 (down false true) rfl rfl χ (fun o ho => ?_) g).2 (hmodχ g)
      rcases hsyms' ho with rfl | rfl
      · exact h1
      · exact h2

/-- Finite satisfiability of `FO²[{⪯, S}]` reduces in polynomial time to finite
satisfiability of `FO²[{⪯₁, S₂}]`. This is the reading of "As a consequence"; the paper
states the consequence without proof. The evident argument: a sentence `φ` is sent to the
conjunction of the axiom and of `φ` with `S₂` written for `S`; as the axiom forces `S₂` to be
the successor of `⪯₁`, the two sentences have the same finite ordered models, up to the name
of the successor.

Paper: "As~a consequence, Theorem~\ref{thm:one-order-one-succ} reproves
$\NExpTime$-completeness of~\mbox{$\FOt[\set{\lesseq,\pS}]$}~\cite[Thm.~3]{ZeumeH16}."
Paper uses: Lax238815.ForcedSuccessor.forced_successor -/
theorem ForcedSuccessor.step2 :
    Reduces (finSatProblem {OrdSym.le 1, OrdSym.succ 1})
      (finSatProblem {OrdSym.le 1, OrdSym.succ 2}) := by
  open OrdRenaming in
  refine ⟨fun w => (Token.and :: tokens (succAxiom : Formula ℕ ℕ)).flatMap Token.bits ++
    widen false true w, polyTime_const_append _ (polyTime_widen false true), fun w => ?_⟩
  constructor
  · rintro ⟨φ, ⟨hφ, hsat⟩, rfl⟩
    have hidx : ∀ o ∈ φ.ordSyms, idx o ≠ 0 := by
      intro o ho
      rcases hφ.1.2 ho with rfl | rfl <;> simp [idx]
    have hcode : (Token.and :: tokens (succAxiom : Formula ℕ ℕ)).flatMap Token.bits ++
        widen false true (code φ) = code (Formula.and succAxiom (ren (up false true) φ)) := by
      rw [code, widen_bits, ins_tokens false true φ hidx, ← List.flatMap_append]
      rfl
    change _ ++ widen false true (code φ) ∈ _
    rw [hcode]
    exact mem_problem_code.2 (translate_mem hφ hsat)
  · rintro ⟨χ, ⟨hχ, hsat⟩, hcode⟩
    obtain ⟨T', hT, hR⟩ := tokens_of_prefix _ (tokens χ) _ hcode.symm
    obtain ⟨T₀, hw, hT₀⟩ := tokens_of_widen false true w T' hR
    cases χ with
    | and χ₁ χ₂ =>
      simp only [tokens, List.cons_append, List.cons.injEq, true_and] at hT
      obtain ⟨rfl, rfl⟩ := tokens_append_inj hT
      have hstrip : T₀ = tokens (ren (down false true) χ₂) := by
        have h := strip_tokens false true χ₂ []
        rw [← hT₀, List.append_nil, strip_ins] at h
        exact h.trans (List.append_nil _)
      exact ⟨ren (down false true) χ₂, translate_back hχ hsat, by rw [hw, hstrip]; rfl⟩
    | atom a =>
      obtain ⟨t, l, e, ht⟩ := atomTokens_head a
      simp only [tokens, e, List.cons_append, List.cons.injEq] at hT
      obtain ⟨rfl, -⟩ := hT
      simp at ht
    | _ => simp [tokens] at hT

/-- Finite satisfiability of `FO²[{⪯₁, S₂}]` is `NExpTime`-complete: Theorem 3.1, as cited.

Paper: "As~a consequence, Theorem~\ref{thm:one-order-one-succ} reproves
$\NExpTime$-completeness of~\mbox{$\FOt[\set{\lesseq,\pS}]$}~\cite[Thm.~3]{ZeumeH16}."
Paper uses: Lax238815.OneOrderOneSucc.one_order_one_succ -/
theorem ForcedSuccessor.step3 :
    Complete NEXPTIME (finSatProblem {OrdSym.le 1, OrdSym.succ 2}) := by
  exact Lax238815.OneOrderOneSucc.one_order_one_succ

/-- Not in the paper: the paper takes for granted that `NExpTime` is closed under
polynomial-time reductions.
Paper uses: none -/
theorem ForcedSuccessor.nexptime_of_reduces {A B : Language}
    (hAB : Reduces A B) (hB : B ∈ NEXPTIME) : A ∈ NEXPTIME := by
  exact NexptimeClosure.mem_NEXPTIME_of_reduces hAB hB

/-- Finite satisfiability of `FO²` reduces in polynomial time to finite satisfiability of
`FO²[{⪯, S}]`, by the test on the kinds of distinguished symbols with both kinds forbidden:
a word in which no token of a distinguished symbol occurs is kept, and every other word is
sent to the code of `¬⊤`, a no-instance. This is a reduction: the code of a sentence has a
token of a distinguished symbol exactly if the sentence mentions one, so the words sent to `¬⊤`
are no-instances of the first problem (a word that is no code is no instance at all) and a
kept code is the code of a sentence of `FO²[{⪯, S}]` only if it is the code of a sentence of
`FO²`; such a sentence has a finite model exactly if it has a finite one ordered with respect
to `{⪯, S}`. -/
theorem ForcedSuccessor.reduces_two_variable :
    Reduces (finSatProblem ∅) (finSatProblem {OrdSym.le 1, OrdSym.succ 1}) :=
  SymbolFilters.reduces_finSat_of_subset true true (Set.empty_subset _) fun o _ => by
    cases o <;> simp [SymbolFilters.forbidden]

/-- Not in the paper: the paper does not say where the lower bound for `FO²[{⪯, S}]` comes
from. It is inherited from `FO²`, as for the theorem on one order and one foreign successor:
a sentence of `FO²` is a sentence of `FO²[{⪯, S}]`, and it has a finite model if and only if
it has a finite ordered one.
Paper uses: Lax238815.TwoVariableHardness.two_variable_hardness -/
theorem ForcedSuccessor.hard_of_two_variable :
    Hard NEXPTIME (finSatProblem {OrdSym.le 1, OrdSym.succ 1}) := by
  exact PolyTimeClosure.Hard.of_reduces Lax238815.TwoVariableHardness.two_variable_hardness
    ForcedSuccessor.reduces_two_variable

/--
---
conclusion: Lax238815.ForcedSuccessor.one_order_succ_complete
assumptions:
  - Lax238815.ForcedSuccessor.forced_successor
  - Lax238815.OneOrderOneSucc.one_order_one_succ
  - Lax238815.TwoVariableHardness.two_variable_hardness
---
The paper states this without proof. The evident argument: as the axiom forces `S₂` to be the
successor of `⪯₁`, finite satisfiability of `FO²[{⪯, S}]` reduces to that of
`FO²[{⪯₁, S₂}]`, which is in `NExpTime` by the theorem on one order and one foreign successor.
Not in the paper: hardness is inherited from `FO²`, as the paper says for that theorem.
-/
theorem ForcedSuccessor :
    Complete NEXPTIME (finSatProblem {OrdSym.le 1, OrdSym.succ 1}) := by
  -- paper: "As a consequence, Theorem 3.1 reproves NExpTime-completeness of FO²[{⪯, S}]."
  have hred : Reduces (finSatProblem {OrdSym.le 1, OrdSym.succ 1})
      (finSatProblem {OrdSym.le 1, OrdSym.succ 2}) := Lax238815Proofs.ForcedSuccessor.step2
  have hthm : Complete NEXPTIME (finSatProblem {OrdSym.le 1, OrdSym.succ 2}) :=
    Lax238815Proofs.ForcedSuccessor.step3
  -- not in the paper: NExpTime is closed under polynomial-time reductions
  have hmem : finSatProblem {OrdSym.le 1, OrdSym.succ 1} ∈ NEXPTIME :=
    Lax238815Proofs.ForcedSuccessor.nexptime_of_reduces hred hthm.1
  -- not in the paper: the lower bound is inherited from FO²
  have hhard : Hard NEXPTIME (finSatProblem {OrdSym.le 1, OrdSym.succ 1}) :=
    Lax238815Proofs.ForcedSuccessor.hard_of_two_variable
  exact ⟨hmem, hhard⟩

end Lax238815Proofs
