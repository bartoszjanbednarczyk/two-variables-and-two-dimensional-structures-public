import Lax238815.FiniteValidity
import Lax238815.Invariance

/-!
---
title: Finite validity as the order-invariance of an implication
type: lemma
---
Fix an $\mathrm{FO}^2$-sentence $\varphi$, and let
$\psi_{<} := \exists x\, (P(x) \wedge \forall y\, (y \leq x))$ contain a fresh
unary predicate $P$. Then $(\neg\varphi) \to \psi_{<}$ is $<$-invariant if and
only if $\varphi$ is satisfied by all finite structures with at least two
elements.

This is Lemma 3.1 of Bednarczyk and Grange, *About the Expressive Power and
Complexity of Order-Invariance with Two Variables* (2025). The sentence
$\varphi$ is an $\mathrm{FO}^2[\emptyset]$-sentence: it has no distinguished
symbols, and may contain equality, constants and predicates of every arity.
The symbol $\leq$ of $\psi_{<}$ is the symbol $\preceq_1$ of a reflexive
linear order. Being $<$-invariant is read as order-successor-invariance, the
invariance of this package; as the symbol $\mathrm{S}_1$ does not occur in
$(\neg\varphi) \to \psi_{<}$, this is order-invariance. The predicate $P$ is
fresh if it occurs in $\varphi$ at no arity; the lemma needs only that it
does not occur as a unary predicate.
-/

namespace Lax238815.InvarianceReduction

open Lax238815.Syntax Lax238815.Invariance
open Lax238815.FiniteValidity

variable {ν κ : Type}

/-- The sentence `ψ_< = ∃x (P(x) ∧ ∀y (y ⪯₁ x))`: where `⪯₁` is a linear
order, it says that there is a largest element and it satisfies `P`. -/
def psiMax (P : ν) : Formula ν κ :=
  .ex .x (.and (Formula.rel P [Term.x]) (.all .y (Formula.le 1 Term.y Term.x)))

/-- `(¬φ) → ψ_<` is order-invariant if and only if `φ` holds in every finite
structure with at least two elements. -/
axiom invariance_reduction (φ : Formula ν κ) (hφ : φ ∈ (FO2 ∅ : Set (Formula ν κ)))
    (P : ν) (hP : ∀ k, (P, k) ∉ φ.preds) :
    Invariant (Formula.imp (.neg φ) (psiMax P)) ↔ ValidAtLeastTwo φ

end Lax238815.InvarianceReduction
