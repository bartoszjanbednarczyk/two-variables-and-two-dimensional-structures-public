import Lax238815.DecisionProblems
import Lax238815.PolynomialTime

/-!
---
title: Finite satisfiability of two-variable logic is hard for nondeterministic exponential time
type: theorem
---
The finite satisfiability problem for $\mathrm{FO}^2$ is
$\mathrm{NExpTime}$-hard, already over signatures without auxiliary non-unary
predicates or constant symbols.

This is the problem for $\mathrm{FO}^2[\emptyset]$, without distinguished
symbols; hardness is hardness under polynomial-time reductions. It is stated
for the problem itself and for its restriction to the sentences over such
signatures, which may use equality.

By the caption of the paper's Table 1, lower bounds carry over from unary to
arbitrary signatures, and every $\mathrm{NExpTime}$ lower bound there is
inherited from $\mathrm{FO}^2$. The caption does not say so, but for the
column of unary auxiliary symbols this inheritance needs the hardness of the
restriction.

The paper cites, in its introduction and in that caption, Corollary 5.4 of
Grädel, Kolaitis and Vardi, *On the Decision Problem for Two-Variable
First-Order Logic* (1997), which is stated for $\mathrm{FO}^2$ with or without
equality. The text before it notes that the sentences of the reduction behind
the lower bound, due to Fürer, are without equality and contain only monadic
relation symbols.

Read with guards on its constraints (3.15) and (3.16), as in the lemma on
bounded tiling of exponential grids, the reduction in the proof of Lemma 3.17
of Pratt-Hartmann's *Fragments of First-Order Logic* (2023) also gives the
hardness of the restriction. The proof of the book's Lemma 3.21 notes that the
sentence $\varphi_c$ of that reduction lies in the book's monadic fragment,
whose formulas, by the definition at the start of Section 3.6, may use
equality but have signatures of unary predicates only, without constants. The
remark after that proof adds that $\varphi_c$ does not feature equality, so
that the book's Lemma 3.21 applies even to two-variable monadic logic without
equality.
-/

namespace Lax238815.TwoVariableHardness

open Lax238815.Syntax Lax238815.DecisionProblems Lax238815.PolynomialTime

/-- Finite satisfiability of `FO²` is `NExpTime`-hard. -/
axiom two_variable_hardness : Hard NEXPTIME (finSatProblem ∅)

/-- Finite satisfiability of `FO²` over signatures without auxiliary non-unary
predicates or constant symbols is `NExpTime`-hard. -/
axiom two_variable_hardness_unary : Hard NEXPTIME (unaryFinSatProblem ∅)

end Lax238815.TwoVariableHardness
