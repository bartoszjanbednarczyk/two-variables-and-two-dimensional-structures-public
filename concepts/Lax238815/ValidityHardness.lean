import Lax238815.DecisionProblems
import Lax238815.FiniteValidity
import Lax238815.PolynomialTime

/-!
---
title: Two-variable validity beyond one element is hard for co-nondeterministic exponential time
type: theorem
---
The finite validity problem for $\mathrm{FO}^2$, over structures with at least
two elements, is $\mathrm{coNExpTime}$-hard.

Bednarczyk and Grange, *About the Expressive Power and Complexity of
Order-Invariance with Two Variables* (2025), derive their Theorem 3.2 from this
statement: they cite Theorem 3 of Fürer (1983) for the hardness of finite
validity, and sketch in a footnote, by relativisation, why the problem over
structures of size at least two is equally hard. The problem asks whether a given
$\mathrm{FO}^2[\emptyset]$-sentence holds in every finite structure with at
least two elements. Such a sentence has no distinguished symbols, but it may
contain equality, constants and predicates of every arity. The inputs are the
codes of sentences, and a word that is not the code of an
$\mathrm{FO}^2[\emptyset]$-sentence is a no-instance. Hardness is hardness
under polynomial-time reductions.
-/

namespace Lax238815.ValidityHardness

open Lax434930.PolynomialTime
open Lax238815.Syntax Lax238815.FiniteValidity Lax238815.SentenceCodes
open Lax238815.DecisionProblems Lax238815.PolynomialTime

/-- The finite validity problem for `FO²` over structures with at least two
elements: the yes-instances are the codes of the `FO²[∅]`-sentences that hold
in every finite structure with at least two elements. -/
def validityProblem : Language :=
  problem {φ | φ ∈ (FO2 ∅ : Set (Formula ℕ ℕ)) ∧ ValidAtLeastTwo φ}

/-- Finite validity of `FO²` over structures with at least two elements is
`coNExpTime`-hard. -/
axiom validity_hardness : Hard coNEXPTIME validityProblem

end Lax238815.ValidityHardness
