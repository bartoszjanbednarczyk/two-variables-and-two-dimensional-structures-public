import Lax238815.Invariance
import Lax238815.Numbering

/-!
---
title: Invariance is decidable for the two-variable fragment with counting
type: corollary
---
Successor-, order-, and order-successor-invariance are decidable for
$\mathrm{C}^2$.

The three problems are stated for the sentences of
$\mathrm{C}^2[\{\mathrm{S}\}]$, of $\mathrm{C}^2[\{\preceq\}]$ and of
$\mathrm{C}^2[\{\preceq, \mathrm{S}\}]$, over arbitrary signatures with
constants. The symbols $\preceq$ and $\mathrm{S}$ are $\preceq_1$ and
$\mathrm{S}_1$.
-/

namespace Lax238815.Counting

open Lax238815.Syntax Lax238815.Invariance Lax238815.Numbering

/-- Order-successor-invariance is decidable for `C²`. -/
axiom order_successor_invariance :
    DecidableSet {φ : Formula ℕ ℕ |
      φ ∈ (C2 {OrdSym.le 1, OrdSym.succ 1} : Set (Formula ℕ ℕ)) ∧ Invariant φ}

/-- Order-invariance is decidable for `C²`. -/
axiom order_invariance :
    DecidableSet {φ : Formula ℕ ℕ |
      φ ∈ (C2 {OrdSym.le 1} : Set (Formula ℕ ℕ)) ∧ Invariant φ}

/-- Successor-invariance is decidable for `C²`. -/
axiom successor_invariance :
    DecidableSet {φ : Formula ℕ ℕ |
      φ ∈ (C2 {OrdSym.succ 1} : Set (Formula ℕ ℕ)) ∧ Invariant φ}

end Lax238815.Counting
