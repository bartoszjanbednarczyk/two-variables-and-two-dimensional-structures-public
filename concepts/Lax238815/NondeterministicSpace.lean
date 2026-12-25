import Lax238815.DecisionProblems

/-!
---
title: Nondeterministic exponential space is contained in exponential space
type: theorem
---
By Savitch's theorem, a nondeterministic algorithm that works in exponential
space yields membership in $\mathrm{ExpSpace}$.

The theorem is stated in the form in which the paper uses it: every language
decidable in nondeterministic exponential space is in $\mathrm{ExpSpace}$,
that is, $\mathrm{NExpSpace} \subseteq \mathrm{ExpSpace}$.
Both classes consist of languages of binary words and are defined by Turing
machines with a read-only input tape and one work tape, all of whose
computation branches halt, with space $2^{p(n)}$ for a polynomial $p$.
-/

namespace Lax238815.NondeterministicSpace

open Lax238815.DecisionProblems

/-- `NExpSpace ⊆ ExpSpace`. -/
axiom nondeterministic_space : NEXPSPACE ⊆ EXPSPACE

end Lax238815.NondeterministicSpace
