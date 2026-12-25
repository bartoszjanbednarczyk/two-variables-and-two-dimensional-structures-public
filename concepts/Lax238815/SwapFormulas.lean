import Lax238815.Syntax

/-!
---
title: The formulas for the swapped order and successor
type: definition
---
Once fresh constants $\mathrm{c}, \mathrm{d}$ name the elements $a, b$, the
swapped order $\preceq^{ab}$ and its successor $\mathrm{S}^{ab}$ become
definable by the following quantifier-free formulas:
$$\theta_{\preceq}(x, y) = \big(x \preceq y \land \neg(x = \mathrm{c} \land
y = \mathrm{d})\big) \lor (x = \mathrm{d} \land y = \mathrm{c}),$$
$$\theta_{\mathrm{S}}(x, y) = \big(\mathrm{S}(x, y) \land x, y \notin
\{\mathrm{c}, \mathrm{d}\}\big) \lor \big(\mathrm{S}(x, \mathrm{c}) \land
y = \mathrm{d}\big) \lor (x = \mathrm{d} \land y = \mathrm{c}) \lor
\big(x = \mathrm{c} \land \mathrm{S}(\mathrm{d}, y)\big),$$
where $x, y \notin \{\mathrm{c}, \mathrm{d}\}$ abbreviates four disequalities.
Replacing in $\varphi$ every atom $t \preceq t'$ by
$\theta_{\preceq}(t, t')$ and every $\mathrm{S}(t, t')$ by
$\theta_{\mathrm{S}}(t, t')$ yields an $\mathrm{FO}^2$-sentence
$\varphi[{\preceq}/\theta_{\preceq}, \mathrm{S}/\theta_{\mathrm{S}}]$ of size
$O(|\varphi|)$.

The symbols $\preceq$ and $\mathrm{S}$ are $\preceq_1$ and $\mathrm{S}_1$, and
the formulas are given for arbitrary terms in place of $x$ and $y$. The
constants $\mathrm{c}, \mathrm{d}$ are arbitrary here, possibly equal; that
they are fresh is a hypothesis of the statement that reduces non-invariance to
finite satisfiability. That the two formulas are quantifier-free is a claim;
that they define the swapped order and its successor, in ordered structures with
$\mathrm{S}(\mathrm{c}, \mathrm{d})$, is a statement of its own. That the
result is an $\mathrm{FO}^2$-sentence is stated for every set $\mathrm{O}$ of
distinguished symbols, and also with counting quantifiers: a sentence of
$\mathrm{C}^2[\mathrm{O}]$ stays in $\mathrm{C}^2[\mathrm{O}]$, and one of
$\mathrm{FO}^2[\mathrm{O}]$ in $\mathrm{FO}^2[\mathrm{O}]$. The constant of
$O(|\varphi|)$ does not depend on $\varphi$, on the two constants or on the
signature.
-/

namespace Lax238815.SwapFormulas

open Lax238815.Syntax

variable {ν κ : Type}

/-- `θ_⪯(s, t)`. -/
def thetaLe (c d : κ) (s t : Term κ) : Formula ν κ :=
  .or
    (.and (Formula.le 1 s t)
      (.neg (.and (Formula.eq s (.const c)) (Formula.eq t (.const d)))))
    (.and (Formula.eq s (.const d)) (Formula.eq t (.const c)))

/-- `s, t ∉ {c, d}`: four disequalities. -/
def notIn (c d : κ) (s t : Term κ) : Formula ν κ :=
  .and (.and (.neg (Formula.eq s (.const c))) (.neg (Formula.eq s (.const d))))
    (.and (.neg (Formula.eq t (.const c))) (.neg (Formula.eq t (.const d))))

/-- `θ_S(s, t)`. -/
def thetaS (c d : κ) (s t : Term κ) : Formula ν κ :=
  .or
    (.or
      (.or
        (.and (Formula.succ 1 s t) (notIn c d s t))
        (.and (Formula.succ 1 s (.const c)) (Formula.eq t (.const d))))
      (.and (Formula.eq s (.const d)) (Formula.eq t (.const c))))
    (.and (Formula.eq s (.const c)) (Formula.succ 1 (.const d) t))

/-- The formulas `θ_⪯` and `θ_S` are quantifier-free. -/
axiom theta_quantifier_free (c d : κ) (s t : Term κ) :
    (thetaLe (ν := ν) c d s t).QuantifierFree ∧ (thetaS (ν := ν) c d s t).QuantifierFree

/-- `φ[⪯/θ_⪯, S/θ_S]`: every atom `s ⪯ t` is replaced by `θ_⪯(s, t)` and
every atom `S(s, t)` by `θ_S(s, t)`. -/
def replace (c d : κ) : Formula ν κ → Formula ν κ
  | .verum => .verum
  | .atom (.ord (.le 1) s t) => thetaLe c d s t
  | .atom (.ord (.succ 1) s t) => thetaS c d s t
  | .atom a => .atom a
  | .neg φ => .neg (replace c d φ)
  | .and φ ψ => .and (replace c d φ) (replace c d ψ)
  | .or φ ψ => .or (replace c d φ) (replace c d ψ)
  | .ex v φ => .ex v (replace c d φ)
  | .all v φ => .all v (replace c d φ)
  | .exGe n v φ => .exGe n v (replace c d φ)

/-- The replacement yields a sentence of the same logic: it keeps
`C²[O]`-sentences in `C²[O]` and `FO²[O]`-sentences in `FO²[O]`. -/
axiom replace_sentence (O : Set OrdSym) (c d : κ) (φ : Formula ν κ) :
    (φ ∈ (C2 O : Set (Formula ν κ)) → replace c d φ ∈ (C2 O : Set (Formula ν κ))) ∧
    (φ ∈ (FO2 O : Set (Formula ν κ)) → replace c d φ ∈ (FO2 O : Set (Formula ν κ)))

/-- The replacement has size `O(|φ|)`. -/
axiom replace_size :
    ∃ c₀ : ℕ, ∀ {ν κ : Type} (c d : κ) (φ : Formula ν κ),
      (replace c d φ).size ≤ c₀ * φ.size

end Lax238815.SwapFormulas
