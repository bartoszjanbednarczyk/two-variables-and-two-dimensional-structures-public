import Lax238815.DecisionProblems
import Lax238815.PolynomialTime

/-!
---
title: One linear order and the successor of another, with unary auxiliary symbols
type: observation
---
The finite satisfiability problem for
$\mathrm{FO}^2[\{\preceq_1, \mathrm{S}_2\}]$ with unary auxiliary symbols is
$\mathrm{NExpTime}$-complete.

The paper states this in its table of results, in the row
$\{\preceq_1, \mathrm{S}_2\}$ and the column of unary auxiliary symbols
($\mathrm{EMSO}^2$), with the theorem on one linear order and the successor of
another as its source; the introduction remarks, after the list of results,
that the two columns of the table now coincide. By the caption of the table,
every $\mathrm{NExpTime}$ lower bound there is inherited from $\mathrm{FO}^2$.

Unary auxiliary symbols are read as in the theorem on two linear orders being
hard for exponential space: the sentences have no constants, and all their
auxiliary predicates are unary, so predicates of arity $0$ are excluded as well.
Completeness is membership in the class together with hardness under
polynomial-time reductions. The instances are the codes of the
$\mathrm{FO}^2[\{\preceq_1, \mathrm{S}_2\}]$-sentences without constants whose
auxiliary predicates are unary; a word that is not such a code is a no-instance.
-/

namespace Lax238815.OneOrderOneSuccUnary

open Lax238815.Syntax Lax238815.DecisionProblems Lax238815.PolynomialTime

/-- Table 1, row `{⪯₁, S₂}`, column of unary auxiliary symbols: finite
satisfiability of `FO²[{⪯₁, S₂}]` over signatures without auxiliary non-unary
predicates or constant symbols is `NExpTime`-complete. -/
axiom one_order_one_succ_unary :
    Complete NEXPTIME (unaryFinSatProblem {OrdSym.le 1, OrdSym.succ 2})

end Lax238815.OneOrderOneSuccUnary
