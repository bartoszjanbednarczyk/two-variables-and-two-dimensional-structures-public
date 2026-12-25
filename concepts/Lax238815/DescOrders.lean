import Lax238815.OrderedStructures
import Lax238815.ConfigurationTree

/-!
---
title: Descendants by two linear orders
type: lemma
---
In every structure with linear orders $\preceq_1$ and $\preceq_2$, the formula
$x \prec_1 y \land y \prec_2 x$ defines a transitive relation. Moreover, the
domain of the $\mathrm{N}$-configuration tree $\mathfrak{A}$ admits linear
orders $\preceq_1$ and $\preceq_2$ such that $a \downarrow^{+} b$ holds in
$\mathfrak{A}$ if and only if $a \prec_1 b$ and $b \prec_2 a$.

The structure of the first part is finite and non-empty.
-/

namespace Lax238815.DescOrders

open Lax238815.Syntax Lax238815.Semantics Lax238815.OrderedStructures
open Lax238815.ConfigurationTree

/-- The formula `s ≺₁ t ∧ t ≺₂ s`. -/
def descBy {ν κ : Type} (s t : Term κ) : Formula ν κ :=
  .and (Formula.lt 1 s t) (Formula.lt 2 t s)

/-- Lemma 5.4, first part: the formula `x ≺₁ y ∧ y ≺₂ x` defines a transitive
relation. -/
axiom desc_transitive {ν κ A : Type} [Finite A] [Nonempty A] (𝔄 : Struct ν κ A) :
    IsLinOrd (𝔄.ord (.le 1)) → IsLinOrd (𝔄.ord (.le 2)) →
    ∀ a b c : A,
      𝔄.Sat (asg a b) (descBy Term.x Term.y) → 𝔄.Sat (asg b c) (descBy Term.x Term.y) →
        𝔄.Sat (asg a c) (descBy Term.x Term.y)

/-- Lemma 5.4, second part: two linear orders on the configuration tree define
`↓⁺`. -/
axiom desc_orders (N : ℕ) :
    ∃ le₁ le₂ : Cell N → Cell N → Prop, IsLinOrd le₁ ∧ IsLinOrd le₂ ∧
      ∀ a b : Cell N, (configTree N).rel .desc [a, b] ↔ (strict le₁ a b ∧ strict le₂ b a)

end Lax238815.DescOrders
