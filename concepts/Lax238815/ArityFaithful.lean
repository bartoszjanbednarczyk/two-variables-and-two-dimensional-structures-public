import Lax238815.ArityReduction
import Lax238815.EqualConstants

/-!
---
title: Back from the output of Step 2 to a model of the sentence
type: observation
---
In Step 2 of the reduction to Scott normal form, let $\mathfrak{B}$ be an
ordered model of the output. We turn $\mathfrak{B}$ into a structure
$\mathfrak{A}$ by interpreting every predicate $\mathrm{R}$ of $\varphi$ of
arity $0$ or at least $3$ as the set of all tuples $w[\bar{b}]$ with
$\mathrm{R}(w) \in \Gamma^{+}$ and
$\mathfrak{B} \models \mathrm{P}_{\mathrm{R}(w)}[\bar{b}]$. By the claim that
the fresh predicates depend only on the tuple,
$\mathfrak{A} \models \gamma[\bar{b}]$ if and only if
$\mathfrak{B} \models \mathrm{P}_{\gamma}[\bar{b}]$, for all
$\gamma \in \Gamma^{+}$ and $\bar{b} \in B^2$. By induction on subformulas,
$\mathfrak{A} \models \varphi$ follows from
$\mathfrak{B} \models \forall x \forall y\, \hat{\varphi}$.

A predicate name is read at the arity of the tuple it is applied to: at tuples
of length $0$ or at least $3$ every name is interpreted as described, and at
tuples of length $1$ or $2$, as well as on the constants and the distinguished
symbols, $\mathfrak{A}$ agrees with $\mathfrak{B}$. The current sentence
$\varphi$ may use counting quantifiers, structures are finite and non-empty,
and an ordered model of the output is one in which distinct constants of
$\varphi$ denote distinct elements, as required from Step 1 on. Together with
the intended interpretation of the fresh predicates, this makes the step
faithful. The passage does not say so itself; it is stated here as the paper
claims it in the proof of the reduction to Scott normal form (all four steps
are faithful) and in the proof of its corollary for counting quantifiers (the
induction on subformulas also goes through counting quantifiers, and none of
Steps 1 to 3 needs a second element in the domain): for every finite domain with
at least one element, $\varphi$ has an ordered model on it in which distinct constants
denote distinct elements if and only if the output has an ordered model on it.
-/

namespace Lax238815.ArityFaithful

open Lax238815.Syntax Lax238815.Semantics Lax238815.OrderedStructures
open Lax238815.ArityReduction Lax238815.FaithfulSteps Lax238815.EqualConstants

variable {ν κ : Type}

/-- The structure `𝔄` obtained from `𝔅`: every predicate `R` is interpreted,
at arity `0` or at least `3`, as the set of all tuples `w[b̄]` with
`R(w) ∈ Γ⁺` and `𝔅 ⊨ P_{R(w)}[b̄]`. Everything else is as in `𝔅`. -/
def back {B : Type} (φ : Formula ν κ) (𝔅 : Struct (ν ⊕ Atom ν κ) κ B) : Struct ν κ B where
  rel R as :=
    if as.length = 0 ∨ 3 ≤ as.length then
      ∃ (w : List (Term κ)) (b₁ b₂ : B), Atom.rel R w ∈ GammaPlus φ ∧
        as = tuple 𝔅 w b₁ b₂ ∧ 𝔅.Sat (asg b₁ b₂) (fresh (Atom.rel R w) Term.x Term.y)
    else 𝔅.rel (Sum.inl R) as
  const := 𝔅.const
  ord := 𝔅.ord

/-- `𝔄 ⊨ γ[b̄]` if and only if `𝔅 ⊨ P_γ[b̄]`, for all `γ ∈ Γ⁺` and
`b̄ ∈ B²`. -/
axiom back_atom {B : Type} [Finite B] [Nonempty B] (O : Set OrdSym) (φ : Formula ν κ)
    (hφ : φ ∈ (C2 O : Set (Formula ν κ)))
    (𝔅 : Struct (ν ⊕ Atom ν κ) κ B) (h𝔅 : IsOutputModel O φ 𝔅)
    (γ : Atom ν κ) (hγ : γ ∈ GammaPlus φ) (b₁ b₂ : B) :
    (back φ 𝔅).Sat (asg b₁ b₂) (.atom γ) ↔ 𝔅.Sat (asg b₁ b₂) (fresh γ Term.x Term.y)

/-- `𝔄 ⊨ φ` follows from `𝔅 ⊨ ∀x∀y φ̂`, for an ordered model `𝔅` of the
output. -/
axiom back_model {B : Type} [Finite B] [Nonempty B] (O : Set OrdSym) (φ : Formula ν κ)
    (hφ : φ ∈ (C2 O : Set (Formula ν κ)))
    (𝔅 : Struct (ν ⊕ Atom ν κ) κ B) (h𝔅 : IsOutputModel O φ 𝔅) :
    (back φ 𝔅).Models φ

/-- Step 2 is faithful, for one-element domains as well: the input has an
ordered model with domain `A` in which distinct constants denote distinct
elements if and only if the output has one. -/
axiom arity_faithful (O : Set OrdSym) (φ : Formula ν κ)
    (hφ : φ ∈ (C2 O : Set (Formula ν κ))) :
    FaithfulFrom 1 (fun A => DistinctModelOn O A φ)
      (fun (_ : Unit) A => ∃ 𝔅 : Struct (ν ⊕ Atom ν κ) κ A, IsOutputModel O φ 𝔅)

end Lax238815.ArityFaithful
