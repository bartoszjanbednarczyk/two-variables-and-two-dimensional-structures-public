import Mathlib.Computability.Halting
import Lax238815.SentenceCodes

/-!
---
title: Decidable sets of sentences
type: definition
---
We assume familiarity with first-order logic, computability and complexity.

Of computability, the statements use one notion, in its standard meaning: a
set of sentences is *decidable* if some algorithm tells, given a sentence,
whether it belongs to the set. Sentences are given by their codes as binary
words, and names of predicates
and of constants are natural numbers; a set of sentences is decidable when the
set of the codes of its members is a computable predicate on binary words.
Computable predicates are those of mathlib: the characteristic function is
computable, for the standard numbering of lists of bits.
-/

namespace Lax238815.Numbering

open Lax434930.PolynomialTime Lax238815.Syntax Lax238815.SentenceCodes

/-- The set `S` of sentences is decidable. -/
def DecidableSet (S : Set (Formula ℕ ℕ)) : Prop :=
  ComputablePred fun w : Word => w ∈ problem S

end Lax238815.Numbering
