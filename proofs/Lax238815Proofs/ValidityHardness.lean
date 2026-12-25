import Lax238815.ValidityHardness
import Lax238815Proofs.Tiling.Hardness

/-!
# Two-variable validity beyond one element is hard for co-nondeterministic exponential time

For a language in `coNExpTime`, its complement reduces to a bounded tiling problem with
grids of side `2 ^ q(n)` (`Lax238815Proofs.TimeToTiling`). The negation of the tiling
sentence of an instance holds in every finite structure with at least two elements if and
only if the instance has no tiling.
-/

namespace Lax238815Proofs

open Lax238815.DecisionProblems Lax238815.PolynomialTime Lax238815.ValidityHardness

/--
---
conclusion: Lax238815.ValidityHardness.validity_hardness
---
The complement of the language reduces to a bounded tiling problem; an input is sent to the
negation of the tiling sentence of its instance, which is valid over the finite structures
with at least two elements exactly if the instance has no tiling.
-/
theorem ValidityHardness : Hard coNEXPTIME validityProblem :=
  Tiling.hard_validity

end Lax238815Proofs
