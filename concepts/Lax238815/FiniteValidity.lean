import Lax238815.Semantics

/-!
---
title: Validity over finite structures with at least two elements
type: definition
---
A sentence is *valid over finite structures with at least two elements* if it
is satisfied by all finite structures with at least two elements.

This is the property in Lemma 3.1 of Bednarczyk and Grange, *About the
Expressive Power and Complexity of Order-Invariance with Two Variables*
(2025); deciding it for $\mathrm{FO}^2$-sentences is the problem that the
paper calls finite $\mathrm{FO}^2$-validity over structures of size at least
two. It is defined for every formula. A formula with free variables is read
under every assignment. The constants and the distinguished symbols are
interpreted arbitrarily, so $\preceq_i$ need not be a linear order. The
statements that use it apply it to $\mathrm{FO}^2[\emptyset]$-sentences,
which have neither free variables nor distinguished symbols.
-/

namespace Lax238815.FiniteValidity

open Lax238815.Syntax Lax238815.Semantics

/-- `φ` holds in every finite structure with at least two elements. -/
def ValidAtLeastTwo {ν κ : Type} (φ : Formula ν κ) : Prop :=
  ∀ (A : Type) [Finite A] (𝔄 : Struct ν κ A), (∃ a b : A, a ≠ b) → 𝔄.Models φ

end Lax238815.FiniteValidity
