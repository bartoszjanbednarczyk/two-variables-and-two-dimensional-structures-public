import Lax238815.OrderedStructures
import Lax238815.SwapFormulas
import Lax238815.SwappedOrder

/-!
---
title: The swapped order and successor are definable
type: observation
---
In every ordered structure with $\mathrm{S}(\mathrm{c}, \mathrm{d})$, the
formulas $\theta_{\preceq}$ and $\theta_{\mathrm{S}}$ define
$\preceq^{\mathrm{c}\mathrm{d}}$ and $\mathrm{S}^{\mathrm{c}\mathrm{d}}$.

The symbols $\preceq$ and $\mathrm{S}$ are $\preceq_1$ and $\mathrm{S}_1$.
Here ordered means ordered with respect to $\{\preceq, \mathrm{S}\}$, and the
structure is finite and non-empty. The constants $\mathrm{c}, \mathrm{d}$ are
any two constants with $\mathrm{S}(\mathrm{c}, \mathrm{d})$.
-/

namespace Lax238815.SwapDefinable

open Lax238815.Syntax Lax238815.Semantics Lax238815.OrderedStructures
open Lax238815.SwapFormulas Lax238815.SwappedOrder

/-- The formulas `θ_⪯` and `θ_S` define the swapped order and its
successor. -/
axiom swap_definable {ν κ A : Type} [Finite A] [Nonempty A] (𝔄 : Struct ν κ A) (c d : κ) :
    Ordered {OrdSym.le 1, OrdSym.succ 1} 𝔄 →
    𝔄.ord (.succ 1) (𝔄.const c) (𝔄.const d) →
    ∀ a b : A,
      (𝔄.Sat (asg a b) (thetaLe c d Term.x Term.y) ↔
        swapped (𝔄.ord (.le 1)) (𝔄.const c) (𝔄.const d) a b) ∧
      (𝔄.Sat (asg a b) (thetaS c d Term.x Term.y) ↔
        succOf (swapped (𝔄.ord (.le 1)) (𝔄.const c) (𝔄.const d)) a b)

end Lax238815.SwapDefinable
