import Lax238815.Invariance
import Lax238815.SwappedOrder

/-!
---
title: Invariance is invariance under swaps of neighbours
type: observation
---
A sentence $\varphi$ is order-successor-invariant if and only if
$(\mathfrak{A}, \preceq, \mathrm{S}) \models \varphi$ implies
$(\mathfrak{A}, \preceq^{ab}, \mathrm{S}^{ab}) \models \varphi$ for all
structures $\mathfrak{A}$, orders $\preceq$, and elements $a, b$ satisfying
$\mathrm{S}(a, b)$.

The sentence is in $\mathrm{C}^2[\{\preceq, \mathrm{S}\}]$, so it may use counting
quantifiers. The symbols $\preceq$ and $\mathrm{S}$ are $\preceq_1$ and
$\mathrm{S}_1$, structures are finite and non-empty, and
$(\mathfrak{A}, \preceq, \mathrm{S})$ is the expansion from the definition of
invariance.
-/

namespace Lax238815.AdjacentSwap

open Lax238815.Syntax Lax238815.Semantics Lax238815.OrderedStructures
open Lax238815.Invariance Lax238815.SwappedOrder

/-- Observation 4.2. -/
axiom adjacent_swap {ν κ : Type} (φ : Formula ν κ)
    (hφ : φ ∈ (C2 {OrdSym.le 1, OrdSym.succ 1} : Set (Formula ν κ))) :
    Invariant φ ↔
      ∀ (A : Type) [Finite A] [Nonempty A] (𝔄 : Struct ν κ A) (le : A → A → Prop)
        (a b : A), IsLinOrd le → succOf le a b →
          (expand 𝔄 le).Models φ → (expand 𝔄 (swapped le a b)).Models φ

end Lax238815.AdjacentSwap
