import Lax238815.OrderedStructures

/-!
---
title: Order-successor-invariance
type: definition
---
A sentence $\varphi \in \mathrm{FO}^2[\{\preceq, \mathrm{S}\}]$ is
*order-successor-invariant*, written
$\varphi \in (\preceq, \mathrm{S})\text{-inv}\,\mathrm{FO}^2$, if, for every
structure $\mathfrak{A}$ without distinguished relations, the truth of
$\varphi$ in the expansion $(\mathfrak{A}, \preceq, \mathrm{S})$ of
$\mathfrak{A}$ by a linear order $\preceq$ on $A$ and its successor
$\mathrm{S}$ does not depend on the choice of $\preceq$. If $\mathrm{S}$ does
not occur in $\varphi$, we speak of *order-invariance* and write
$\varphi \in {\preceq}\text{-inv}\,\mathrm{FO}^2$; if $\preceq$ does not, we
speak of *successor-invariance*.

The symbols $\preceq$ and $\mathrm{S}$ are $\preceq_1$ and $\mathrm{S}_1$.
Structures are finite and non-empty. The expansion overwrites the
interpretation of $\preceq_1$ and $\mathrm{S}_1$, so it is defined for every
structure. The property is defined for every formula; the three invariances
are this one property, applied to sentences over $\{\preceq, \mathrm{S}\}$,
over $\{\preceq\}$ and over $\{\mathrm{S}\}$, which the statements that use it
require. The notations $(\preceq, \mathrm{S})\text{-inv}\,\mathrm{FO}^2$ and
${\preceq}\text{-inv}\,\mathrm{FO}^2$ are not defined: the statements speak of
the invariant sentences of a given set.
-/

namespace Lax238815.Invariance

open Lax238815.Syntax Lax238815.Semantics Lax238815.OrderedStructures

variable {ν κ A : Type}

/-- The expansion `(𝔄, ⪯, S)` of `𝔄` by the linear order `⪯`, as `⪯₁`, and by
its successor relation `S`, as `S₁`. -/
def expand (𝔄 : Struct ν κ A) (le : A → A → Prop) : Struct ν κ A where
  rel := 𝔄.rel
  const := 𝔄.const
  ord
    | .le 1 => le
    | .succ 1 => succOf le
    | o => 𝔄.ord o

/-- `φ` is order-successor-invariant: its truth in `(𝔄, ⪯, S)` does not depend
on the choice of the linear order `⪯`. -/
def Invariant (φ : Formula ν κ) : Prop :=
  ∀ (A : Type) [Finite A] [Nonempty A] (𝔄 : Struct ν κ A) (le le' : A → A → Prop),
    IsLinOrd le → IsLinOrd le' →
      ((expand 𝔄 le).Models φ ↔ (expand 𝔄 le').Models φ)

end Lax238815.Invariance
