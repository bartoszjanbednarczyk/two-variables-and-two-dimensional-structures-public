import Lax238815.BoundedTiling
import Lax238815.DecisionProblems
import Lax238815.PolynomialTime

/-!
---
title: Nondeterministic exponential time reduces to bounded tiling
type: lemma
---
For every problem $P$ in $\mathrm{NExpTime}$ there are a tiling system
$(C, H, V)$ and a polynomial $q$ with $q(n) \geq n$ for all $n$ such that $P$
reduces in polynomial time to the bounded tiling problem
$\mathrm{BTP}\langle C, H, V, 2^{q(n)} \rangle$.

This is a consequence of Lemma 3.16 of Pratt-Hartmann's *Fragments of
First-Order Logic* (2023), the one that the book's method for
$\mathrm{NExpTime}$-hardness needs. The lemma says that, for inflationary $f$
(that is, $f(n) \geq n$), every problem in $\mathrm{NTIME}(f)$ is many-one
log-space reducible to some problem $\mathrm{BTP}\langle C, H, V, f \rangle$;
the discussion before it builds the reduction from a length-preserving map.
Apart from the reading of the initial condition along the bottom row, the
statement differs from the lemma in four ways. The time bounds are
$2^{p(n)}$ for polynomials $p$ only. The side of the grid is $2^{q(n)}$ for a
polynomial $q$ that need not be $p$: a run of $2^{p(n)}$ steps has
$2^{p(n)} + 1$ configurations, and the machines are those of the archive's
library (lax-434930), with a read-only input tape and a work tape, whose
heads and input need room as well. The condition $q(n) \geq n$ makes every
instance $c$ shorter than the side $2^{q(|c|)}$ of its grid. Reductions are
polynomial-time, not log-space, and need not preserve length: the empty word
is a yes-instance of each of these tiling problems that has a yes-instance at
all, and a length-preserving map sends the empty word to itself, so such a
map reduces no nonempty problem that lacks the empty word to a tiling
problem.
-/

namespace Lax238815.TimeToTiling

open Lax434930.PolynomialTime
open Lax238815.BoundedTiling Lax238815.DecisionProblems Lax238815.PolynomialTime

/-- Every language in `NExpTime` reduces in polynomial time to a bounded
tiling problem with grids of side `2^q(n)`, where `q(n) ≥ n`. -/
axiom time_to_tiling (A : Language) (hA : A ∈ NEXPTIME) :
    ∃ (k : ℕ) (T : TilingSystem (Fin k)) (q : Polynomial ℕ),
      (∀ n, n ≤ q.eval n) ∧ Reduces A (BTP T fun n => 2 ^ q.eval n)

end Lax238815.TimeToTiling
