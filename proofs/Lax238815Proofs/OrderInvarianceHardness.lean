import Lax238815.OrderInvarianceHardness
import Lax238815Proofs.Tiling.Hardness

/-!
# Order-invariance of two-variable sentences is hard for co-nondeterministic exponential time

For a language in `coNExpTime`, its complement reduces to a bounded tiling problem with
grids of side `2 ^ q(n)` (`Lax238815Proofs.TimeToTiling`). For the tiling sentence `φ` of
an instance, the sentence `(¬¬φ) → ψ_<` is order-invariant if and only if `¬φ` holds in
every finite structure with at least two elements (`Lax238815Proofs.InvarianceReduction`),
that is, if and only if the instance has no tiling.
-/

namespace Lax238815Proofs

open Lax238815.Syntax Lax238815.DecisionProblems Lax238815.PolynomialTime

/--
---
conclusion: Lax238815.OrderInvarianceHardness.order_invariance_hardness
---
The complement of the language reduces to a bounded tiling problem; an input is sent to
the sentence `(¬¬φ) → ψ_<` for the tiling sentence `φ` of its instance, which is
order-invariant exactly if the instance has no tiling.
-/
theorem OrderInvarianceHardness : Hard coNEXPTIME (invarianceProblem {OrdSym.le 1}) :=
  Tiling.hard_invariance

end Lax238815Proofs
