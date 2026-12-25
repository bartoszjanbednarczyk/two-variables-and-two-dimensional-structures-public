import Lax434930.SpaceBounds
import Lax238815.OrderedStructures
import Lax238815.Invariance
import Lax238815.SentenceCodes

/-!
---
title: The decision problems and the complexity classes
type: definition
---
The *finite satisfiability problem* for $\mathrm{FO}^2[\mathrm{O}]$ asks
whether a given $\mathrm{FO}^2[\mathrm{O}]$-sentence $\varphi$ has a finite
ordered model. The symbols of $\varphi$ outside $\mathrm{O}$, called
*auxiliary*, are interpreted arbitrarily.

The passage states only the finite satisfiability problem. Also defined here
are the problem of the paper's theorem on invariance and the complexity
classes, which the paper assumes known: those of its theorems, and
$\mathrm{NExpSpace}$, which only a proof uses. The *invariance
problem* asks whether a given $\mathrm{FO}^2[\mathrm{O}]$-sentence is
order-successor-invariant. Invariance is with respect to $\preceq_1$ and
$\mathrm{S}_1$, as in the definition of order-successor-invariance; the
problem is meant for $\mathrm{O} = \{\preceq_1, \mathrm{S}_1\}$ and
$\mathrm{O} = \{\preceq_1\}$. A language is in $\mathrm{NExpTime}$ if a
nondeterministic Turing machine decides it within $2^{p(n)}$ steps on inputs
of length $n$, for some polynomial $p$; it is in $\mathrm{coNExpTime}$ if its
complement is in $\mathrm{NExpTime}$; and it is in $\mathrm{ExpSpace}$ (in
$\mathrm{NExpSpace}$) if a deterministic (a nondeterministic) Turing machine
decides it using at most $2^{p(n)}$ cells of its work tape, for some
polynomial $p$.

Also defined here is the restriction of the finite satisfiability problem to
the sentences without auxiliary non-unary predicates or constant symbols. It
is read as the case of unary auxiliary symbols, which the paper distinguishes
from the general one in the sentence after the passage. Its sentences may use
equality, and hardness and completeness results for unary auxiliary symbols
are stated for it.

The inputs of the three problems are the codes of sentences; a word that is not
the code of an $\mathrm{FO}^2[\mathrm{O}]$-sentence is a no-instance, and so is,
for the restriction, the code of a sentence with a constant or with an
auxiliary predicate of arity other than $1$. The machines are those of the
archive's library of classical complexity classes (lax-434930): a read-only
input tape, one work tape, finitely many possible actions in every situation,
all computation branches halting, and acceptance by some branch. Its classes
of deterministic and nondeterministic space are used with the bound
$2^{p(n)}$, and time is the number of steps of a branch.
-/

namespace Lax238815.DecisionProblems

open Lax434930.PolynomialTime Lax434930.SpaceMachines Lax434930.SpaceBounds
open Lax238815.Syntax Lax238815.OrderedStructures Lax238815.Invariance
open Lax238815.SentenceCodes

/-- The finite satisfiability problem for `FO²[O]`: the yes-instances are the
codes of the `FO²[O]`-sentences with a finite ordered model. -/
def finSatProblem (O : Set OrdSym) : Language :=
  problem {φ | φ ∈ (FO2 O : Set (Formula ℕ ℕ)) ∧ FinSat O φ}

/-- The finite satisfiability problem for `FO²[O]` over signatures without
auxiliary non-unary predicates or constant symbols. -/
def unaryFinSatProblem (O : Set OrdSym) : Language :=
  problem {φ | φ ∈ (FO2 O : Set (Formula ℕ ℕ)) ∧ φ.UnaryAuxiliary ∧ FinSat O φ}

/-- The invariance problem for `FO²[O]`: the yes-instances are the codes of
the order-successor-invariant `FO²[O]`-sentences. -/
def invarianceProblem (O : Set OrdSym) : Language :=
  problem {φ | φ ∈ (FO2 O : Set (Formula ℕ ℕ)) ∧ Invariant φ}

/-- The languages decided by a nondeterministic machine all of whose
computation branches on inputs of length `n` have at most `t n` steps. -/
def NTIME (t : ℕ → ℕ) : Set Language :=
  {A | ∃ M : Machine, M.Decides A ∧
    ∀ (w : Word) (n : ℕ) (c : M.Config), M.Run w n c → n ≤ t w.length}

/-- `NExpTime`: nondeterministic time `2^p(n)` for a polynomial `p`. -/
def NEXPTIME : Set Language :=
  {A | ∃ p : Polynomial ℕ, A ∈ NTIME fun n => 2 ^ p.eval n}

/-- `coNExpTime`: the languages whose complement is in `NExpTime`. -/
def coNEXPTIME : Set Language := {A | Aᶜ ∈ NEXPTIME}

/-- `ExpSpace`: deterministic space `2^p(n)` for a polynomial `p`. -/
def EXPSPACE : Set Language :=
  {A | ∃ p : Polynomial ℕ, A ∈ DSPACE fun n => 2 ^ p.eval n}

/-- `NExpSpace`: nondeterministic space `2^p(n)` for a polynomial `p`. -/
def NEXPSPACE : Set Language :=
  {A | ∃ p : Polynomial ℕ, A ∈ NSPACE fun n => 2 ^ p.eval n}

end Lax238815.DecisionProblems
