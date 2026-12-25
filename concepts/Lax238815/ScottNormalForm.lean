import Lax238815.OrderedStructures

/-!
---
title: Scott normal form
type: definition
---
An $\mathrm{FO}^2[\mathrm{O}]$-sentence is in *Scott normal form* if its
signature is constant-free and carries only predicates of arity $1$ or $2$, and
it reads
$$\forall x \forall y\, \chi \land \bigwedge_{i \leq m} \forall x \exists y\,
(x \neq y \land \chi_i),$$
with quantifier-free *universal conjunct* $\chi$ and *existential conjuncts*
$\chi_i$.

The existential conjuncts are indexed by
$0, \ldots, m-1$, and the big conjunction is nested to the right and ends with
$\top$. There may be no existential conjuncts at all. A sentence is in Scott
normal form only if it is literally of this shape.
-/

namespace Lax238815.ScottNormalForm

open Lax238815.Syntax Lax238815.Semantics Lax238815.OrderedStructures

variable {ν κ : Type}

/-- The sentence `∀x∀y χ ∧ ⋀ᵢ ∀x∃y (x ≠ y ∧ χᵢ)`. -/
def scott {m : ℕ} (χ : Formula ν κ) (χs : Fin m → Formula ν κ) : Formula ν κ :=
  .and (.all .x (.all .y χ))
    (Formula.bigAnd (List.ofFn fun i =>
      .all .x (.ex .y (.and (.neg (Formula.eq Term.x Term.y)) (χs i)))))

/-- `χ` and `χ₁, …, χₘ` are the conjuncts of an `FO²[O]`-sentence in Scott
normal form: they are quantifier-free, and the sentence built from them is in
`FO²[O]`, has no constants, and has only predicates of arity `1` or `2`. -/
def IsNormalForm (O : Set OrdSym) {m : ℕ} (χ : Formula ν κ) (χs : Fin m → Formula ν κ) :
    Prop :=
  χ.QuantifierFree ∧ (∀ i, (χs i).QuantifierFree) ∧
    scott χ χs ∈ (FO2 O : Set (Formula ν κ)) ∧ (scott χ χs).UnaryBinary

/-- `φ` is an `FO²[O]`-sentence in Scott normal form. -/
def InNormalForm (O : Set OrdSym) (φ : Formula ν κ) : Prop :=
  ∃ (m : ℕ) (χ : Formula ν κ) (χs : Fin m → Formula ν κ),
    IsNormalForm O χ χs ∧ φ = scott χ χs

end Lax238815.ScottNormalForm
