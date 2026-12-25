import Lax238815.ArityReduction

/-!
---
title: The intended interpretation of the fresh predicates
type: observation
---
In Step 2 of the reduction to Scott normal form, every ordered model of
$\varphi$ becomes one of the output once we interpret the predicates
$\mathrm{P}_{\gamma}$ as intended. Conversely, let $\mathfrak{B}$ be an ordered
model of the output. For a word $w$ over $\mathrm{C} \cup \{x, y\}$ and a pair
$\bar{b} \in B^2$, let $w[\bar{b}]$ be the tuple obtained from $w$ by replacing
$x$ by the first element of $\bar{b}$ and $y$ by the second one. If a variable
does not occur in $\gamma$, then the truth of $\mathrm{P}_{\gamma}[\bar{b}]$
does not depend on the corresponding element of $\bar{b}$: apply $(\heartsuit)$
to the substitution that maps both variables to the other one.

The predicate $\mathrm{P}_{\gamma}$ is *interpreted as intended* if it holds
for a pair $\bar{b}$ exactly when $\gamma$ holds under $x, y \mapsto \bar{b}$;
this is done for every atom $\gamma$, and the old predicates, the constants
and the distinguished symbols are kept. The current sentence $\varphi$ may use
counting quantifiers, and its models are the ordered ones in which distinct
constants denote distinct elements, as required from Step 1 on. Structures are
finite and non-empty. In the second claim, $\gamma$ ranges over $\Gamma^{+}$,
and $\mathrm{P}_{\gamma}[\bar{b}]$ is the truth of
$\mathrm{P}_{\gamma}(x, y)$ under $x, y \mapsto \bar{b}$. The tuple
$w[\bar{b}]$ is defined together with the construction.
-/

namespace Lax238815.ArityIntended

open Lax238815.Syntax Lax238815.Semantics Lax238815.OrderedStructures
open Lax238815.ArityReduction

variable {ν κ : Type}

/-- The structure `𝔄` with the predicates `P_γ` interpreted as intended: `P_γ`
holds for the pair `(b₁, b₂)` if and only if `γ` holds in `𝔄` under `x ↦ b₁`,
`y ↦ b₂`. The old predicates, the constants and the distinguished symbols are
those of `𝔄`. -/
def intended {A : Type} (𝔄 : Struct ν κ A) : Struct (ν ⊕ Atom ν κ) κ A where
  rel
    | Sum.inl R, as => 𝔄.rel R as
    | Sum.inr γ, as => ∃ b₁ b₂, as = [b₁, b₂] ∧ 𝔄.HoldsAtom (asg b₁ b₂) γ
  const := 𝔄.const
  ord := 𝔄.ord

/-- Every ordered model of `φ` in which distinct constants denote distinct
elements becomes an ordered model of the output of Step 2 once the predicates
`P_γ` are interpreted as intended. -/
axiom intended_model {A : Type} [Finite A] [Nonempty A] (O : Set OrdSym) (φ : Formula ν κ)
    (hφ : φ ∈ (C2 O : Set (Formula ν κ))) (𝔄 : Struct ν κ A)
    (hord : Ordered O 𝔄) (hmod : 𝔄.Models φ)
    (hdist : ∀ c ∈ φ.consts, ∀ d ∈ φ.consts, 𝔄.const c = 𝔄.const d → c = d) :
    IsOutputModel O φ (intended 𝔄)

/-- In an ordered model of the output: if a variable does not occur in
`γ ∈ Γ⁺`, then the truth of `P_γ[b̄]` does not depend on the corresponding
element of `b̄`. -/
axiom absent_variable {B : Type} [Finite B] [Nonempty B] (O : Set OrdSym) (φ : Formula ν κ)
    (hφ : φ ∈ (C2 O : Set (Formula ν κ)))
    (𝔅 : Struct (ν ⊕ Atom ν κ) κ B) (h𝔅 : IsOutputModel O φ 𝔅)
    (γ : Atom ν κ) (hγ : γ ∈ GammaPlus φ) :
    (Var.x ∉ γ.vars → ∀ b₁ b₁' b₂ : B,
      𝔅.Sat (asg b₁ b₂) (fresh γ Term.x Term.y) ↔
        𝔅.Sat (asg b₁' b₂) (fresh γ Term.x Term.y)) ∧
    (Var.y ∉ γ.vars → ∀ b₁ b₂ b₂' : B,
      𝔅.Sat (asg b₁ b₂) (fresh γ Term.x Term.y) ↔
        𝔅.Sat (asg b₁ b₂') (fresh γ Term.x Term.y))

end Lax238815.ArityIntended
