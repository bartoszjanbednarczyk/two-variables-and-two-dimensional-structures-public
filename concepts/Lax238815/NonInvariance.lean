import Lax238815.Invariance
import Lax238815.SwapFormulas

/-!
---
title: Non-invariance as finite satisfiability
type: observation
---
Let $\varphi \in \mathrm{FO}^2[\{\preceq, \mathrm{S}\}]$, and let
$\mathrm{c}, \mathrm{d}$ be fresh constants. Then $\varphi$ is
order-successor-invariant if and only if
$$\psi_{\varphi} = \mathrm{S}(\mathrm{c}, \mathrm{d}) \land \varphi \land
\neg\varphi[{\preceq}/\theta_{\preceq}, \mathrm{S}/\theta_{\mathrm{S}}]$$
is not finitely satisfiable.

The symbols $\preceq$ and $\mathrm{S}$ are $\preceq_1$ and $\mathrm{S}_1$. The
constants are fresh if they are distinct and do not occur in $\varphi$; the
statement is for any two such constants of the type of constant symbols.
Finitely satisfiable means having a finite model that is ordered with respect to
$\{\preceq, \mathrm{S}\}$. The statement is given for every sentence of
$\mathrm{C}^2[\{\preceq, \mathrm{S}\}]$, so the sentence may use counting
quantifiers.
-/

namespace Lax238815.NonInvariance

open Lax238815.Syntax Lax238815.OrderedStructures
open Lax238815.Invariance Lax238815.SwapFormulas

/-- `ψ_φ`: the sentence `S(c, d) ∧ φ ∧ ¬φ[⪯/θ_⪯, S/θ_S]`. -/
def psi {ν κ : Type} (c d : κ) (φ : Formula ν κ) : Formula ν κ :=
  .and (Formula.succ 1 (.const c) (.const d)) (.and φ (.neg (replace c d φ)))

/-- A sentence is order-successor-invariant if and only if `ψ_φ` is not
finitely satisfiable. -/
axiom non_invariance {ν κ : Type} (φ : Formula ν κ)
    (hφ : φ ∈ (C2 {OrdSym.le 1, OrdSym.succ 1} : Set (Formula ν κ)))
    (c d : κ) (hcd : c ≠ d) (hc : c ∉ φ.consts) (hd : d ∉ φ.consts) :
    Invariant φ ↔ ¬ FinSat {OrdSym.le 1, OrdSym.succ 1} (psi c d φ)

end Lax238815.NonInvariance
