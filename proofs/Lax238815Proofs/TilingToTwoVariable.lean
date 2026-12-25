import Lax238815.TilingToTwoVariable
import Lax238815Proofs.Tiling.Code
import Lax238815Proofs.Tiling.Semantics

/-!
# Bounded tiling of exponential grids reduces to finite satisfiability of two-variable logic

The reduction sends an instance `c` of the bounded tiling problem with grids of side
`2 ^ q(n)` to the code of the tiling sentence of `c` for `q(|c|)` binary digits. The code is
computable in polynomial time (`Lax238815Proofs.Tiling.polyTime_code_tilingSentence`), and the
sentence has a finite model if and only if `c` is a yes-instance
(`Lax238815Proofs.Tiling.mem_finSatProblem_iff`).

The statement for the problem over signatures without auxiliary non-unary predicates or
constant symbols uses the same reduction: the tiling sentence has no constants and only unary
predicates, so its code is a yes-instance of this problem exactly for the positive instances
(`Lax238815Proofs.Tiling.mem_unaryFinSatProblem_iff`).
-/

namespace Lax238815Proofs

open Lax238815.BoundedTiling Lax238815.DecisionProblems Lax238815.PolynomialTime
open Lax238815.SentenceCodes Lax238815Proofs.Tiling

/--
---
conclusion: Lax238815.TilingToTwoVariable.tiling_to_two_variable_unary
---
The map `c ↦ code (tilingSentence T (q.eval c.length) c)`, as for the unrestricted problem, is
a reduction into the problem over signatures without auxiliary non-unary predicates or
constant symbols: the tiling sentence has no constants and only unary predicates
(`Lax238815Proofs.Tiling.tilingSentence_unaryAuxiliary`).
-/
theorem TilingToTwoVariable.tiling_to_two_variable_unary {k : ℕ} (T : TilingSystem (Fin k))
    (q : Polynomial ℕ) (hq : ∀ n, n ≤ q.eval n) :
    Reduces (BTP T fun n => 2 ^ q.eval n) (unaryFinSatProblem ∅) :=
  ⟨fun c => code (tilingSentence T (q.eval c.length) c), polyTime_code_tilingSentence T q,
    fun c => (mem_unaryFinSatProblem_iff T q hq c).symm⟩

/--
---
conclusion: Lax238815.TilingToTwoVariable.tiling_to_two_variable
---
The map `c ↦ code (tilingSentence T (q.eval c.length) c)` is a polynomial-time reduction:
the sentence is finitely satisfiable if and only if the grid of side `2 ^ q(|c|)` has a
tiling with initial condition `c`.
-/
theorem TilingToTwoVariable {k : ℕ} (T : TilingSystem (Fin k))
    (q : Polynomial ℕ) (hq : ∀ n, n ≤ q.eval n) :
    Reduces (BTP T fun n => 2 ^ q.eval n) (finSatProblem ∅) :=
  ⟨fun c => code (tilingSentence T (q.eval c.length) c), polyTime_code_tilingSentence T q,
    fun c => (mem_finSatProblem_iff T q hq c).symm⟩

end Lax238815Proofs
