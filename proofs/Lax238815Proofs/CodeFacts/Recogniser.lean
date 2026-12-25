import Mathlib.Computability.RE
import Lax238815Proofs.CodeFacts.Tokenizer
import Lax238815Proofs.CodeFacts.Good
import Lax238815Proofs.CodeFacts.Closure

/-!
# The codes of good formulas form a primitive recursive set

A word is the code of a good formula exactly if the stack machine accepts the tokens into
which the word splits and these tokens write the word back. Both tests are primitive
recursive: the machine is a fold over the tokens whose state is a stack of obligations, and
its action is a finite table. In particular, the set of the codes of all formulas is
decidable, and so is the complement of a decidable set of formulas.

The numberings of the tokens and of the obligations are local to the modules that use them; the
results are about binary words with their standard numbering.
-/

namespace Lax238815Proofs.CodeFacts

open Lax434930.PolynomialTime Lax238815.Syntax Lax238815.SentenceCodes Lax238815.Numbering

/-- A numbering of the obligations of the stack machine, of which there are finitely
many. -/
noncomputable abbrev oblPrimcodable : Primcodable Obl :=
  Primcodable.ofEquiv (Fin (Fintype.card Obl)) (Fintype.equivFin Obl)

attribute [local instance] tokenPrimcodable tokenFinite oblPrimcodable

/-- The action of the stack machine is primitive recursive: it is a finite table. -/
theorem act_primrec (p : Opts) : Primrec₂ (act p) :=
  Primrec.dom_finite _

/-- One step of the stack machine is primitive recursive. -/
theorem step_primrec (p : Opts) : Primrec₂ (step p) := by
  have hinner : Primrec₂ fun (q : (Option (List Obl) × Token) × List Obl)
      (x : Obl × List Obl) => (act p x.1 q.1.2).map (· ++ x.2) :=
    Primrec.option_map
      ((act_primrec p).comp (Primrec.fst.comp Primrec.snd)
        (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
      (Primrec.list_append.comp Primrec.snd
        (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))).to₂
  have hcases : Primrec₂ fun (q : Option (List Obl) × Token) (st : List Obl) =>
      List.casesOn (motive := fun _ => Option (List Obl)) st none
        fun o r => (act p o q.2).map (· ++ r) :=
    Primrec.list_casesOn Primrec.snd (Primrec.const none) hinner
  refine (Primrec.option_bind Primrec.fst hcases).of_eq fun q => ?_
  obtain ⟨s, t⟩ := q
  cases s with
  | none => rfl
  | some st => cases st <;> rfl

/-- The state of the stack machine after a list of tokens is a primitive recursive function
of the initial state and the list. -/
theorem run_primrec (p : Opts) : Primrec₂ (run p) :=
  Primrec.list_foldl Primrec.snd Primrec.fst
    ((step_primrec p).comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂

/-- A word is the code of a good formula exactly if the stack machine accepts its tokens
and the tokens write the word back. -/
theorem mem_problem_good_iff {p : Opts} {b : Bnd} {w : Word} :
    w ∈ problem {φ | Good p b φ} ↔
      run p (some [Obl.form b]) (toks w) = some [] ∧ (toks w).flatMap Token.bits = w := by
  constructor
  · rintro ⟨φ, hφ, rfl⟩
    rw [toks_code]
    exact ⟨run_eq_some_nil_iff.2 ⟨φ, hφ, rfl⟩, rfl⟩
  · rintro ⟨hr, hw⟩
    obtain ⟨φ, hφ, ht⟩ := run_eq_some_nil_iff.1 hr
    exact ⟨φ, hφ, by rw [← hw, ht]; rfl⟩

/-- The set of the codes of the good formulas is primitive recursive. -/
theorem primrecPred_problem_good (p : Opts) (b : Bnd) :
    PrimrecPred fun w : Word => w ∈ problem {φ | Good p b φ} := by
  have hrun : PrimrecPred fun w : Word => run p (some [Obl.form b]) (toks w) = some [] :=
    Primrec.eq.comp ((run_primrec p).comp (Primrec.const _) toks_primrec) (Primrec.const _)
  have hback : PrimrecPred fun w : Word => (toks w).flatMap Token.bits = w :=
    Primrec.eq.comp (Primrec.list_flatMap toks_primrec (bits_primrec.comp Primrec.snd).to₂)
      Primrec.id
  exact (hrun.and hback).of_eq fun w => mem_problem_good_iff.symm

/-- The set of the good formulas is decidable. -/
theorem decidableSet_good (p : Opts) (b : Bnd) : DecidableSet {φ | Good p b φ} :=
  (primrecPred_problem_good p b).computablePred

/-- The set of the codes of formulas is primitive recursive. -/
theorem primrecPred_range_code : PrimrecPred fun w : Word => w ∈ Set.range code := by
  refine (primrecPred_problem_good ⟨true, true, true, true⟩ (true, true)).of_eq fun w => ?_
  have h : {φ | Good ⟨true, true, true, true⟩ (true, true) φ} = Set.univ :=
    Set.eq_univ_of_forall good_all
  rw [h, problem_univ]

/-- Whether a word is the code of a formula is decidable. -/
theorem computablePred_range_code : ComputablePred fun w : Word => w ∈ Set.range code :=
  primrecPred_range_code.computablePred

/-- The set of all formulas is decidable. -/
theorem decidableSet_univ : DecidableSet Set.univ := by
  unfold DecidableSet
  rw [problem_univ]
  exact computablePred_range_code

/-- The complement of a decidable set of formulas is decidable. -/
theorem decidableSet_compl {S : Set (Formula ℕ ℕ)} (hS : DecidableSet S) :
    DecidableSet Sᶜ := by
  rw [Set.compl_eq_univ_sdiff]
  exact decidableSet_diff decidableSet_univ hS

/-- The set of the formulas that have a property is decidable if, on the codes of formulas,
the property is a decidable test. -/
theorem decidableSet_of_computablePred {Q : Formula ℕ ℕ → Prop} {P : Word → Prop}
    (hP : ComputablePred P) (h : ∀ φ, Q φ ↔ P (code φ)) : DecidableSet {φ | Q φ} := by
  have := decidableSet_sep decidableSet_univ hP fun φ _ => h φ
  simpa using this

end Lax238815Proofs.CodeFacts
