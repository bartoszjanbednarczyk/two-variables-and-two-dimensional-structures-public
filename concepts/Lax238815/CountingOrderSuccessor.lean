import Lax238815.OrderedStructures
import Lax238815.Numbering

/-!
---
title: Finite satisfiability with counting over a linear order and its successor is decidable
type: theorem
---
Finite satisfiability of the two-variable fragment with counting quantifiers
$\mathrm{C}^2$ over a linear order and its successor is decidable, for
sentences without constants whose predicates have arity $1$ or $2$.

The linear order and its successor are $\preceq_1$ and $\mathrm{S}_1$. The paper
cites Theorem 6.20 of Charatonik and Witkowski, *Two-Variable Logic with Counting
and a Linear Order* (2016), for this result; it is taken from there and not
proved here.
-/

namespace Lax238815.CountingOrderSuccessor

open Lax238815.Syntax Lax238815.OrderedStructures Lax238815.Numbering

/-- Finite satisfiability of `C²[{⪯, S}]` is decidable for sentences without
constants whose predicates have arity `1` or `2`. -/
axiom counting_order_successor :
    DecidableSet {φ : Formula ℕ ℕ |
      φ ∈ (C2 {OrdSym.le 1, OrdSym.succ 1} : Set (Formula ℕ ℕ)) ∧ φ.UnaryBinary ∧
        FinSat {OrdSym.le 1, OrdSym.succ 1} φ}

end Lax238815.CountingOrderSuccessor
