import Lax238815.DecisionProblems
import Lax238815.PolynomialTime

/-!
---
title: Order-invariance of two-variable sentences is hard for co-nondeterministic exponential time
type: theorem
---
Deciding whether an $\mathrm{FO}^2[\{\preceq\}]$-sentence is order-invariant
is $\mathrm{coNExpTime}$-hard.

The symbol $\preceq$ is $\preceq_1$; hardness is hardness under
polynomial-time reductions. The paper cites Theorem 3.2 of Bednarczyk and Grange,
*About the Expressive Power and Complexity of Order-Invariance with Two
Variables* (2025).
-/

namespace Lax238815.OrderInvarianceHardness

open Lax238815.Syntax Lax238815.DecisionProblems Lax238815.PolynomialTime

/-- Order-invariance of `FO²` is `coNExpTime`-hard. -/
axiom order_invariance_hardness : Hard coNEXPTIME (invarianceProblem {OrdSym.le 1})

end Lax238815.OrderInvarianceHardness
