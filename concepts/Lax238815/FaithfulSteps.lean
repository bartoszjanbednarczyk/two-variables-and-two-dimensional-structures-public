import Mathlib.SetTheory.Cardinal.Finite
import Lax238815.OrderedStructures

/-!
---
title: Faithful steps
type: definition
---
We call a step of the reduction to Scott normal form *faithful* if, for every
finite set $A$ with at least two elements, its input has an ordered model with
domain $A$ if and only if some run of the step outputs a sentence with such a
model.

A step is described by two properties of a domain $A$: that its input has an
ordered model with domain $A$, and that the output of a given run has one. The
least number of elements of $A$ is a parameter, which is $2$ in the definition
above; it is $1$ for the steps that are faithful for one-element domains as
well. In Steps 1 to 3 of the reduction, the models are those in which distinct
constants denote distinct elements, except for the input of Step 1 and for the
output of Step 3: the latter has no constants, and its ordered models are the
ordered structures that satisfy its conjuncts.
-/

namespace Lax238815.FaithfulSteps

open Lax238815.Syntax Lax238815.Semantics Lax238815.OrderedStructures

variable {ν κ : Type}

/-- `φ` has an ordered model with domain `A`. -/
def ModelOn (O : Set OrdSym) (A : Type) (φ : Formula ν κ) : Prop :=
  ∃ 𝔄 : Struct ν κ A, Ordered O 𝔄 ∧ 𝔄.Models φ

/-- A step is faithful for domains with at least `n` elements: for every
finite `A` with at least `n` elements, the input has an ordered model with
domain `A` (`In A`) if and only if the output of some run `r` has one
(`Out r A`). -/
def FaithfulFrom (n : ℕ) {ι : Type} (In : Type → Prop) (Out : ι → Type → Prop) : Prop :=
  ∀ (A : Type) [Finite A], n ≤ Nat.card A → (In A ↔ ∃ r : ι, Out r A)

/-- A step is faithful: it is faithful for domains with at least two
elements. -/
def Faithful {ι : Type} (In : Type → Prop) (Out : ι → Type → Prop) : Prop :=
  FaithfulFrom 2 In Out

end Lax238815.FaithfulSteps
