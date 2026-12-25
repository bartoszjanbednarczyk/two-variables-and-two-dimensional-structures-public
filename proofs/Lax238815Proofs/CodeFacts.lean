import Lax238815Proofs.CodeFacts.Closure
import Lax238815Proofs.CodeFacts.OrdScan

/-!
# Basic facts about the coding of formulas by binary words

The coding of two-variable formulas by binary words is injective, the set of the codes is
decidable, and so are the decision problems of the syntactic fragments. The modules of this
development:

* `Readability`: unique readability of the tokens of numbers, terms, atoms and formulas,
  injectivity of the coding, and a bound on the number of terms of a list by the number of
  its tokens;
* `Closure`: decidable sets of formulas are closed under intersection, union and
  difference; a subset of a decidable set cut out by a decidable test on codes, by the runs
  of a nondeterministic polynomial-time procedure or by a reduction is decidable;
* `Tokenizer`: the splitting of a word into tokens, a primitive recursive function;
* `Machine`: a stack machine that reads formulas in prefix notation, and the proof that it
  accepts exactly the tokens of the good formulas;
* `Good`: the good formulas in terms of free variables, counting quantifiers, constants and
  arities;
* `Recogniser`: the codes of the good formulas form a primitive recursive set; the set of
  all codes and complements of decidable sets;
* `OrdScan`: the test whether the distinguished symbols of a formula belong to a finite
  set.

This module derives the decidability of the fragments: for a finite set `O` of
distinguished symbols, the sets `C²[O]` and `FO²[O]` of sentences are decidable, and so are
their subsets of the sentences without constants whose predicates are unary or binary, or
all unary. The sets of all sentences, of the formulas without counting quantifiers, and of
the formulas without constants whose predicates are unary or binary are decidable as well.

All statements are about binary words with the standard numbering of lists of bits.
-/

namespace Lax238815Proofs.CodeFacts

open Lax434930.PolynomialTime Lax238815.Syntax Lax238815.SentenceCodes Lax238815.Numbering

variable {O : Set OrdSym} {S T : Set (Formula ℕ ℕ)}

/-- Two sets of formulas with the same members are decidable together. -/
theorem decidableSet_congr (h : ∀ φ, φ ∈ S ↔ φ ∈ T) (hS : DecidableSet S) : DecidableSet T :=
  Set.ext h ▸ hS

/-- The set of the formulas of a set `F` that have two properties is decidable if the
formulas of `F` with the first property form a decidable set and, on their codes, the
second property is a decidable test. -/
theorem decidableSet_sep_and {F : Set (Formula ℕ ℕ)} {R Q : Formula ℕ ℕ → Prop}
    {P : Word → Prop} (hF : DecidableSet {φ | φ ∈ F ∧ R φ}) (hP : ComputablePred P)
    (h : ∀ φ ∈ F, R φ → (Q φ ↔ P (code φ))) : DecidableSet {φ | φ ∈ F ∧ R φ ∧ Q φ} :=
  decidableSet_congr (fun _ => and_assoc)
    (decidableSet_sep hF hP fun φ hφ => h φ hφ.1 hφ.2)

/-- The good formulas whose distinguished symbols belong to a finite set form a decidable
set. -/
theorem decidableSet_good_ordSyms (p : Opts) (b : Bnd) (hO : O.Finite) :
    DecidableSet {φ | Good p b φ ∧ φ.ordSyms ⊆ O} :=
  decidableSet_sep_ordSyms (decidableSet_good p b) hO

/-- The set of all sentences is decidable. -/
theorem decidableSet_isSentence : DecidableSet {φ : Formula ℕ ℕ | φ.IsSentence} :=
  decidableSet_congr (fun _ => good_sentence_iff)
    (decidableSet_good ⟨true, true, true, true⟩ (false, false))

/-- The set of the formulas without counting quantifiers is decidable. -/
theorem decidableSet_countingFree : DecidableSet {φ : Formula ℕ ℕ | φ.CountingFree} :=
  decidableSet_congr (fun φ => by simp [good_iff, Bnd.toSet_both])
    (decidableSet_good ⟨false, true, true, true⟩ (true, true))

/-- The set of the formulas without constants whose predicates are unary or binary is
decidable. -/
theorem decidableSet_unaryBinary : DecidableSet {φ : Formula ℕ ℕ | φ.UnaryBinary} :=
  decidableSet_congr (fun φ => by simp [good_iff, Bnd.toSet_both, Formula.UnaryBinary])
    (decidableSet_good ⟨true, false, false, true⟩ (true, true))

/-- The set of the formulas without constants whose predicates are unary is decidable. -/
theorem decidableSet_unaryAuxiliary : DecidableSet {φ : Formula ℕ ℕ | φ.UnaryAuxiliary} :=
  decidableSet_congr (fun φ => by simp [good_iff, Bnd.toSet_both, Formula.UnaryAuxiliary])
    (decidableSet_good ⟨true, false, false, false⟩ (true, true))

/-- The formulas whose distinguished symbols belong to a finite set form a decidable
set. -/
theorem decidableSet_ordSyms (hO : O.Finite) :
    DecidableSet {φ : Formula ℕ ℕ | φ.ordSyms ⊆ O} :=
  decidableSet_congr (fun φ => by simp) (decidableSet_sep_ordSyms decidableSet_univ hO)

/-- `C²[O]` is decidable for a finite set `O` of distinguished symbols. -/
theorem decidableSet_C2 (hO : O.Finite) : DecidableSet (C2 O) :=
  decidableSet_congr (fun φ => by simp [C2, good_sentence_iff])
    (decidableSet_good_ordSyms ⟨true, true, true, true⟩ (false, false) hO)

/-- `FO²[O]` is decidable for a finite set `O` of distinguished symbols. -/
theorem decidableSet_FO2 (hO : O.Finite) : DecidableSet (FO2 O) :=
  decidableSet_congr
    (fun φ => by simp only [FO2, C2, good_countingFree_iff, Set.mem_ofPred_eq]; tauto)
    (decidableSet_good_ordSyms ⟨false, true, true, true⟩ (false, false) hO)

/-- The sentences of `C²[O]` without constants whose predicates are unary or binary form a
decidable set, for a finite set `O` of distinguished symbols. -/
theorem decidableSet_C2_unaryBinary (hO : O.Finite) :
    DecidableSet {φ : Formula ℕ ℕ | φ ∈ (C2 O : Set (Formula ℕ ℕ)) ∧ φ.UnaryBinary} :=
  decidableSet_congr
    (fun φ => by simp only [C2, good_unaryBinary_iff, Set.mem_ofPred_eq]; simp; tauto)
    (decidableSet_good_ordSyms ⟨true, false, false, true⟩ (false, false) hO)

/-- The sentences of `FO²[O]` without constants whose predicates are unary or binary form a
decidable set, for a finite set `O` of distinguished symbols. -/
theorem decidableSet_FO2_unaryBinary (hO : O.Finite) :
    DecidableSet {φ : Formula ℕ ℕ | φ ∈ (FO2 O : Set (Formula ℕ ℕ)) ∧ φ.UnaryBinary} :=
  decidableSet_congr
    (fun φ => by simp only [FO2, C2, good_unaryBinary_iff, Set.mem_ofPred_eq]; simp; tauto)
    (decidableSet_good_ordSyms ⟨false, false, false, true⟩ (false, false) hO)

/-- The sentences of `C²[O]` without constants whose predicates are unary form a decidable
set, for a finite set `O` of distinguished symbols. -/
theorem decidableSet_C2_unaryAuxiliary (hO : O.Finite) :
    DecidableSet {φ : Formula ℕ ℕ | φ ∈ (C2 O : Set (Formula ℕ ℕ)) ∧ φ.UnaryAuxiliary} :=
  decidableSet_congr
    (fun φ => by simp only [C2, good_unaryAuxiliary_iff, Set.mem_ofPred_eq]; simp; tauto)
    (decidableSet_good_ordSyms ⟨true, false, false, false⟩ (false, false) hO)

/-- The sentences of `FO²[O]` without constants whose predicates are unary form a decidable
set, for a finite set `O` of distinguished symbols. -/
theorem decidableSet_FO2_unaryAuxiliary (hO : O.Finite) :
    DecidableSet {φ : Formula ℕ ℕ | φ ∈ (FO2 O : Set (Formula ℕ ℕ)) ∧ φ.UnaryAuxiliary} :=
  decidableSet_congr
    (fun φ => by simp only [FO2, C2, good_unaryAuxiliary_iff, Set.mem_ofPred_eq]; simp; tauto)
    (decidableSet_good_ordSyms ⟨false, false, false, false⟩ (false, false) hO)

/-- The numbering of binary words in the notion of a decidable set of formulas is the
standard numbering of lists of bits. -/
example (S : Set (Formula ℕ ℕ)) :
    DecidableSet S = @ComputablePred (List Bool) (@Primcodable.list Bool Primcodable.bool)
      (fun w => w ∈ problem S) :=
  rfl

/-- The fragment of the sentences with one order and its successor is decidable. -/
example : DecidableSet (C2 {OrdSym.le 1, OrdSym.succ 1} : Set (Formula ℕ ℕ)) :=
  decidableSet_C2 (Set.toFinite _)

/-- A set of sentences of a fragment as it occurs in the statements about satisfiability:
it is decidable if the last condition is a decidable test on codes. -/
example {Q : Formula ℕ ℕ → Prop} {P : Word → Prop} (hP : ComputablePred P)
    (h : ∀ φ : Formula ℕ ℕ, Q φ ↔ P (code φ)) :
    DecidableSet {φ : Formula ℕ ℕ |
      φ ∈ (C2 {OrdSym.le 1, OrdSym.succ 1} : Set (Formula ℕ ℕ)) ∧ φ.UnaryBinary ∧ Q φ} :=
  decidableSet_sep_and (decidableSet_C2_unaryBinary (Set.toFinite _)) hP fun φ _ _ => h φ

end Lax238815Proofs.CodeFacts
