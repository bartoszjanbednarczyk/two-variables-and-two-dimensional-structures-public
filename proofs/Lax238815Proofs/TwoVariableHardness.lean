import Lax238815.TwoVariableHardness
import Lax238815Proofs.Tiling.Hardness

/-!
# Finite satisfiability of two-variable logic is hard for nondeterministic exponential time

Every language in `NExpTime` reduces to a bounded tiling problem with grids of side
`2 ^ q(n)` (`Lax238815Proofs.TimeToTiling`), and every such tiling problem reduces to finite
satisfiability of two-variable logic (`Lax238815Proofs.TilingToTwoVariable`).

The statement for the problem over signatures without auxiliary non-unary predicates or
constant symbols follows in the same way from the reduction from tilings into that problem
(`Lax238815Proofs.TilingToTwoVariable.tiling_to_two_variable_unary`).
-/

namespace Lax238815Proofs

open Lax238815.DecisionProblems Lax238815.PolynomialTime

/--
---
conclusion: Lax238815.TwoVariableHardness.two_variable_hardness_unary
---
A language in `NExpTime` reduces to a bounded tiling problem with grids of side `2 ^ q(n)`,
and this problem reduces, by the map that sends an instance to its tiling sentence, to the
problem over signatures without auxiliary non-unary predicates or constant symbols, since
the tiling sentence has no constants and only unary predicates.
-/
theorem TwoVariableHardness.two_variable_hardness_unary :
    Hard NEXPTIME (unaryFinSatProblem ∅) :=
  Tiling.hard_unaryFinSat

/--
---
conclusion: Lax238815.TwoVariableHardness.two_variable_hardness
---
A language in `NExpTime` reduces to a bounded tiling problem with grids of side `2 ^ q(n)`,
and this problem reduces to finite satisfiability by the map that sends an instance to its
tiling sentence.
-/
theorem TwoVariableHardness : Hard NEXPTIME (finSatProblem ∅) :=
  Tiling.hard_finSat

end Lax238815Proofs
