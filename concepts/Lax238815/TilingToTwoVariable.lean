import Lax238815.BoundedTiling
import Lax238815.DecisionProblems
import Lax238815.PolynomialTime

/-!
---
title: Bounded tiling of exponential grids reduces to finite satisfiability of two-variable logic
type: lemma
---
For every tiling system $(C, H, V)$ and every polynomial $q$ with
$q(n) \geq n$ for all $n$, the bounded tiling problem
$\mathrm{BTP}\langle C, H, V, 2^{q(n)} \rangle$ reduces in polynomial time to
the finite satisfiability problem for $\mathrm{FO}^2$, already over signatures
without auxiliary non-unary predicates or constant symbols.

This generalises the reduction in the proof of Lemma 3.17 of Pratt-Hartmann's
*Fragments of First-Order Logic* (2023); the lemma itself is the
$\mathrm{NExpTime}$-hardness of satisfiability for $\mathrm{FO}^2$, which
coincides with finite satisfiability. For grids of side $2^n$, the book
constructs from an instance $c$ a sentence $\varphi_c$, with unary predicates
only and without equality, that is satisfiable if and only if $c$ is a
positive instance. Its constraints (3.15) and (3.16) are read here with the
guards $\lambda_X(x)$ and $\lambda_Y(x)$, that is, for cells that have a
right, respectively an upper, neighbour; as printed, without the guards, they
also relate the last column to the first and the last row to the first, and
the equivalence fails.

The book notes that grids of side $2^{q(n)}$, for polynomials $q$, suffice for
$\mathrm{NExpTime}$-hardness, but does not carry the construction out for
them; the statement is for these grids. The condition $q(n) \geq n$ is the one
that the reduction from $\mathrm{NExpTime}$ provides. The colours are the
numbers below some $k$. The target is the problem for
$\mathrm{FO}^2[\emptyset]$, without distinguished symbols; a reduction is a
polynomial-time map on words, and need not send a no-instance to the code of a
sentence.

The statement is made for the problem itself and for its restriction to the
sentences over signatures without auxiliary non-unary predicates or constant
symbols; with the reduction from $\mathrm{NExpTime}$, the second gives the
hardness of finite satisfiability over such signatures. The sentences of the
restricted problem may use equality. The book's $\varphi_c$ has unary
predicates only, no constants and no equality. The book's Lemma 3.21 is the
$\mathrm{NExpTime}$-hardness of satisfiability for the monadic fragment; its
proof notes that $\varphi_c$ lies in that fragment, whose formulas, by the
book's definition at the start of its Section 3.6, may use equality but have
signatures of unary predicates only, without constants, and the remark after
that proof adds that $\varphi_c$ does not feature equality.
-/

namespace Lax238815.TilingToTwoVariable

open Lax238815.BoundedTiling
open Lax238815.DecisionProblems Lax238815.PolynomialTime

/-- A bounded tiling problem with grids of side `2^q(n)`, where `q(n) ≥ n`,
reduces in polynomial time to finite satisfiability of `FO²`. -/
axiom tiling_to_two_variable {k : ℕ} (T : TilingSystem (Fin k))
    (q : Polynomial ℕ) (hq : ∀ n, n ≤ q.eval n) :
    Reduces (BTP T fun n => 2 ^ q.eval n) (finSatProblem ∅)

/-- A bounded tiling problem with grids of side `2^q(n)`, where `q(n) ≥ n`,
reduces in polynomial time to finite satisfiability of `FO²` over signatures
without auxiliary non-unary predicates or constant symbols. -/
axiom tiling_to_two_variable_unary {k : ℕ} (T : TilingSystem (Fin k))
    (q : Polynomial ℕ) (hq : ∀ n, n ≤ q.eval n) :
    Reduces (BTP T fun n => 2 ^ q.eval n) (unaryFinSatProblem ∅)

end Lax238815.TilingToTwoVariable
