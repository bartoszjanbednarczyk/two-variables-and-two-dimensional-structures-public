import Lax238815.DecisionProblems
import Lax238815.PolynomialTime

/-!
---
title: Two linear orders are hard for exponential space
type: theorem
---
The finite satisfiability problem for
$\mathrm{FO}^2[\{\preceq_1, \preceq_2\}]$ is $\mathrm{ExpSpace}$-hard, already
over signatures without auxiliary non-unary predicates or constant symbols.

Hardness is hardness under polynomial-time reductions. It is stated for the
problem itself and for its restriction to the sentences over such signatures.
-/

namespace Lax238815.ExpspaceHardness

open Lax238815.Syntax Lax238815.DecisionProblems Lax238815.PolynomialTime

/-- Theorem 5.1. -/
axiom expspace_hardness :
    Hard EXPSPACE (finSatProblem {OrdSym.le 1, OrdSym.le 2})

/-- Theorem 5.1, over signatures without auxiliary non-unary predicates or
constant symbols. -/
axiom expspace_hardness_unary :
    Hard EXPSPACE (unaryFinSatProblem {OrdSym.le 1, OrdSym.le 2})

end Lax238815.ExpspaceHardness
