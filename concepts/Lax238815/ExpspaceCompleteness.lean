import Lax238815.DecisionProblems
import Lax238815.PolynomialTime

/-!
---
title: Two linear orders, with or without the successor of one, are complete for exponential space
type: observation
---
The finite satisfiability problems for
$\mathrm{FO}^2[\{\preceq_1, \preceq_2\}]$ and
$\mathrm{FO}^2[\{\preceq_1, \mathrm{S}_1, \preceq_2\}]$ are
$\mathrm{ExpSpace}$-complete, with and without auxiliary binary symbols.

The paper states this in its introduction, after the list of results, as
following together from the theorem on two linear orders being hard for
exponential space and the theorem on two linear orders and one successor in
exponential space. Its table of results states it in both columns of the rows
$\{\preceq_1, \preceq_2\}$ and $\{\preceq_1, \mathrm{S}_1, \preceq_2\}$, with
the two theorems as its source, and its conclusions state that the two logics
are $\mathrm{ExpSpace}$-complete, without naming the auxiliary symbols.

The phrase *with auxiliary binary symbols* is read as with arbitrary auxiliary
symbols, constants and predicates of any arity included, as in the column of
arbitrary auxiliary symbols of the table and in the theorem on two linear orders
and one successor in exponential space; the next sentence of the introduction
adds that constants and higher arities come for free as well. The phrase
*without auxiliary binary symbols* is read as over signatures without auxiliary
non-unary predicates or constant symbols, as in the theorem on two linear orders
being hard for exponential space and in the column of unary auxiliary symbols:
the sentences have no constants, and all their auxiliary predicates are unary,
so predicates of arity $0$ are excluded as well.

Completeness is membership in the class together with hardness under
polynomial-time reductions. For each of the two sets $\mathrm{O}$ of
distinguished symbols there are two statements: one for the problem whose
instances are the codes of all $\mathrm{FO}^2[\mathrm{O}]$-sentences, and one
for its restriction to the codes of the $\mathrm{FO}^2[\mathrm{O}]$-sentences
without constants whose auxiliary predicates are unary. In each of the two
problems, a word that is not the code of a sentence of its kind is a no-instance.
-/

namespace Lax238815.ExpspaceCompleteness

open Lax238815.Syntax Lax238815.DecisionProblems Lax238815.PolynomialTime

/-- Introduction, after the list of results, and Table 1, row `{⪯₁, ⪯₂}`, column
of arbitrary auxiliary symbols: finite satisfiability of `FO²[{⪯₁, ⪯₂}]` with
arbitrary auxiliary symbols is `ExpSpace`-complete. -/
axiom two_orders_complete :
    Complete EXPSPACE (finSatProblem {OrdSym.le 1, OrdSym.le 2})

/-- Introduction, after the list of results, and Table 1, row `{⪯₁, ⪯₂}`, column
of unary auxiliary symbols: finite satisfiability of `FO²[{⪯₁, ⪯₂}]` over
signatures without auxiliary non-unary predicates or constant symbols is
`ExpSpace`-complete. -/
axiom two_orders_complete_unary :
    Complete EXPSPACE (unaryFinSatProblem {OrdSym.le 1, OrdSym.le 2})

/-- Introduction, after the list of results, and Table 1, row `{⪯₁, S₁, ⪯₂}`,
column of arbitrary auxiliary symbols: finite satisfiability of
`FO²[{⪯₁, S₁, ⪯₂}]` with arbitrary auxiliary symbols is `ExpSpace`-complete. -/
axiom two_orders_one_succ_complete :
    Complete EXPSPACE (finSatProblem {OrdSym.le 1, OrdSym.succ 1, OrdSym.le 2})

/-- Introduction, after the list of results, and Table 1, row `{⪯₁, S₁, ⪯₂}`,
column of unary auxiliary symbols: finite satisfiability of `FO²[{⪯₁, S₁, ⪯₂}]`
over signatures without auxiliary non-unary predicates or constant symbols is
`ExpSpace`-complete. -/
axiom two_orders_one_succ_complete_unary :
    Complete EXPSPACE (unaryFinSatProblem {OrdSym.le 1, OrdSym.succ 1, OrdSym.le 2})

end Lax238815.ExpspaceCompleteness
