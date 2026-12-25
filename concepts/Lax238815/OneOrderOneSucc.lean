import Lax238815.DecisionProblems
import Lax238815.PolynomialTime

/-!
---
title: One linear order and the successor of another
type: theorem
---
The finite satisfiability problem for
$\mathrm{FO}^2[\{\preceq_1, \mathrm{S}_2\}]$ is $\mathrm{NExpTime}$-complete,
even with arbitrary-arity auxiliary predicates and constants.

Completeness is membership in the class together with hardness under
polynomial-time reductions. The instances are the codes of all
$\mathrm{FO}^2[\{\preceq_1, \mathrm{S}_2\}]$-sentences, with predicates of any
arity and with constants.
-/

namespace Lax238815.OneOrderOneSucc

open Lax238815.Syntax Lax238815.DecisionProblems Lax238815.PolynomialTime

/-- Theorem 3.1. -/
axiom one_order_one_succ :
    Complete NEXPTIME (finSatProblem {OrdSym.le 1, OrdSym.succ 2})

end Lax238815.OneOrderOneSucc
