import Lax238815.DecisionProblems

/-!
---
title: Two linear orders and one successor in exponential space
type: theorem
---
The finite satisfiability problem for
$\mathrm{FO}^2[\{\preceq_1, \mathrm{S}_1, \preceq_2\}]$ is in
$\mathrm{ExpSpace}$, even over signatures with arbitrary auxiliary symbols.

The instances are the codes of all
$\mathrm{FO}^2[\{\preceq_1, \mathrm{S}_1, \preceq_2\}]$-sentences, with
predicates of any arity and with constants; a word that is not such a code is
a no-instance. Space is measured in the length of the code.
-/

namespace Lax238815.ExpspaceMembership

open Lax238815.Syntax Lax238815.DecisionProblems

/-- Theorem 6.1. -/
axiom expspace_membership :
    finSatProblem {OrdSym.le 1, OrdSym.succ 1, OrdSym.le 2} ∈ EXPSPACE

end Lax238815.ExpspaceMembership
