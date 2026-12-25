import Lax238815.Invariance
import Lax238815.SwapFormulas

/-!
---
title: Order-non-invariance as finite satisfiability
type: observation
---
For order-invariance alone, $\mathrm{S}$ is unnecessary: replace
$\mathrm{S}(\mathrm{c}, \mathrm{d})$ in $\psi_{\varphi}$ by
$\mathrm{c} \prec \mathrm{d} \land \neg\exists x\, (\mathrm{c} \prec x \land
x \prec \mathrm{d})$. That is, let $\varphi$ be a sentence with no distinguished
symbol other than $\preceq$, and let $\mathrm{c}, \mathrm{d}$ be fresh constants.
Then $\varphi$ is order-invariant if and only if
$$\big(\mathrm{c} \prec \mathrm{d} \land \neg\exists x\, (\mathrm{c} \prec x
\land x \prec \mathrm{d})\big) \land \varphi \land
\neg\varphi[{\preceq}/\theta_{\preceq}, \mathrm{S}/\theta_{\mathrm{S}}]$$
is not finitely satisfiable.

The symbol $\preceq$ is $\preceq_1$, and $s \prec t$ stands for
$s \preceq t \land \neg(t \preceq s)$. The constants are fresh if they are
distinct and do not occur in $\varphi$. Finitely satisfiable means having a
finite model that is ordered with respect to $\{\preceq\}$. As $\mathrm{S}$
does not occur in $\varphi$, the replacement changes only the atoms
$t \preceq t'$. The sentence $\varphi$ is in $\mathrm{C}^2[\{\preceq\}]$, so it may
use counting quantifiers. The sentence $\psi_{\varphi}$ is the one from the
reduction of non-invariance to finite satisfiability.
-/

namespace Lax238815.OrderNonInvariance

open Lax238815.Syntax Lax238815.OrderedStructures
open Lax238815.Invariance Lax238815.SwapFormulas

/-- `c ≺ d ∧ ¬∃x (c ≺ x ∧ x ≺ d)`: the constant `d` names the successor of the
element named by `c`. -/
def neighbours {ν κ : Type} (c d : κ) : Formula ν κ :=
  .and (Formula.lt 1 (.const c) (.const d))
    (.neg (.ex .x (.and (Formula.lt 1 (.const c) Term.x) (Formula.lt 1 Term.x (.const d)))))

/-- The sentence `ψ_φ` with `S(c, d)` replaced by
`c ≺ d ∧ ¬∃x (c ≺ x ∧ x ≺ d)`. -/
def psiOrder {ν κ : Type} (c d : κ) (φ : Formula ν κ) : Formula ν κ :=
  .and (neighbours c d) (.and φ (.neg (replace c d φ)))

/-- A sentence over `{⪯}` is order-invariant if and only if `ψ_φ`, with
`S(c, d)` replaced, is not finitely satisfiable. -/
axiom order_non_invariance {ν κ : Type} (φ : Formula ν κ)
    (hφ : φ ∈ (C2 {OrdSym.le 1} : Set (Formula ν κ)))
    (c d : κ) (hcd : c ≠ d) (hc : c ∉ φ.consts) (hd : d ∉ φ.consts) :
    Invariant φ ↔ ¬ FinSat {OrdSym.le 1} (psiOrder c d φ)

end Lax238815.OrderNonInvariance
