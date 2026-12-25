import Lax238815.ArityReduction

/-!
---
title: The fresh predicates depend only on the tuple
type: claim
---
In Step 2 of the reduction to Scott normal form, let $\mathfrak{B}$ be an
ordered model of the output. Let $\mathrm{R}(w), \mathrm{R}(w') \in \Gamma^{+}$
and $\bar{b}, \bar{b}' \in B^2$ satisfy $w[\bar{b}] = w'[\bar{b}']$. Then
$\mathfrak{B} \models \mathrm{P}_{\mathrm{R}(w)}[\bar{b}]$ if and only if
$\mathfrak{B} \models \mathrm{P}_{\mathrm{R}(w')}[\bar{b}']$.

The current sentence may use counting quantifiers, and distinct constants
denote distinct elements, as required from Step 1 on.
-/

namespace Lax238815.Surrogates

open Lax238815.Syntax Lax238815.Semantics Lax238815.OrderedStructures
open Lax238815.ArityReduction

/-- Claim A.1. -/
axiom surrogates {ν κ B : Type} [Finite B] [Nonempty B] (O : Set OrdSym) (φ : Formula ν κ)
    (hφ : φ ∈ (C2 O : Set (Formula ν κ)))
    (𝔅 : Struct (ν ⊕ Atom ν κ) κ B) (h𝔅 : IsOutputModel O φ 𝔅)
    (R : ν) (w w' : List (Term κ))
    (hw : Atom.rel R w ∈ GammaPlus φ) (hw' : Atom.rel R w' ∈ GammaPlus φ)
    (b₁ b₂ b₁' b₂' : B) (heq : tuple 𝔅 w b₁ b₂ = tuple 𝔅 w' b₁' b₂') :
    𝔅.Sat (asg b₁ b₂) (fresh (Atom.rel R w) Term.x Term.y) ↔
      𝔅.Sat (asg b₁' b₂') (fresh (Atom.rel R w') Term.x Term.y)

end Lax238815.Surrogates
