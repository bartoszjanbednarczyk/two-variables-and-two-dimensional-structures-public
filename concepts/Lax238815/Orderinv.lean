import Lax238815.DecisionProblems
import Lax238815.PolynomialTime

/-!
---
title: Deciding order-invariance and order-successor-invariance
type: theorem
---
Deciding whether an $\mathrm{FO}^2[\{\preceq, \mathrm{S}\}]$-sentence is
order-successor-invariant is $\mathrm{coNExpTime}$-complete. The same holds
for order-invariance of $\mathrm{FO}^2[\{\preceq\}]$-sentences.

The symbols $\preceq$ and $\mathrm{S}$ are $\preceq_1$ and $\mathrm{S}_1$.
Completeness is membership in the class together with hardness under
polynomial-time reductions.
-/

namespace Lax238815.Orderinv

open Lax238815.Syntax Lax238815.DecisionProblems Lax238815.PolynomialTime

/-- Theorem 4.1, order-successor-invariance. -/
axiom order_successor_invariance :
    Complete coNEXPTIME (invarianceProblem {OrdSym.le 1, OrdSym.succ 1})

/-- Theorem 4.1, order-invariance. -/
axiom order_invariance :
    Complete coNEXPTIME (invarianceProblem {OrdSym.le 1})

end Lax238815.Orderinv
