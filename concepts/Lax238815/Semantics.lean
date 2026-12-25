import Mathlib.Data.Finset.Card
import Mathlib.Logic.Function.Basic
import Lax238815.Syntax

/-!
---
title: Structures and satisfaction
type: definition
---
We assume familiarity with first-order logic, computability and complexity.
Structures $\mathfrak{A}, \mathfrak{B}$ are written in Fraktur and their
domains $A, B$ in Roman; all of them are *finite* and non-empty. A formula
with free variables $x, y$ is written $\varphi(x, y)$, or $\varphi(t, t')$
with terms in their place, or $\varphi[a, b]$ with elements assigned to them;
a *sentence* has none.

The paper assumes the semantics known; it is the standard one. A structure
$\mathfrak{A}$ with domain $A$ interprets every predicate name at every arity
by a relation on $A$, every constant symbol by an element of $A$, and every
distinguished symbol $\preceq_i$ and $\mathrm{S}_i$ by a binary relation on
$A$. A formula is evaluated under an assignment of elements to $x$ and $y$;
$\varphi[a, b]$ stands for the assignment $x \mapsto a$, $y \mapsto b$. The
notation $\varphi(t, t')$ has no counterpart here: such formulas are built
with the terms in place, and where a given formula is used with other terms, as
in $\chi(x, x)$, this is explained there. The quantifier
$\exists^{\geq n} v\, \varphi$, which the paper introduces with $\mathrm{C}^2$
without spelling out its meaning, holds if at least $n$ elements can be assigned
to $v$ so that $\varphi$ holds. We write $\mathfrak{A} \models \varphi$ if
$\varphi$ holds in $\mathfrak{A}$ under every assignment; for a sentence the
assignment does not matter. The domain of a structure is a type; the statements
about structures ask for it to be finite and non-empty, except for two that hold
over every domain: that a structure matches exactly one guess of equal
constants, and that the formulas for comparisons of depths and positions express
them. Sentences are defined with the formulas.
-/

namespace Lax238815.Semantics

open Lax238815.Syntax

/-- A structure with domain `A`, over predicate names `ν` and constant symbols
`κ`. A predicate name applied to `n` terms is read at arity `n`, so `rel P`
takes the list of its arguments. -/
structure Struct (ν κ A : Type) where
  /-- The interpretation of the predicate names, at every arity. -/
  rel : ν → List A → Prop
  /-- The interpretation of the constant symbols. -/
  const : κ → A
  /-- The interpretation of the distinguished symbols `⪯ᵢ` and `Sᵢ`. -/
  ord : OrdSym → A → A → Prop

variable {ν κ A : Type}

/-- The assignment `x ↦ a`, `y ↦ b`. -/
def asg (a b : A) : Var → A
  | .x => a
  | .y => b

namespace Struct

/-- The value of a term under an assignment. -/
def val (𝔄 : Struct ν κ A) (g : Var → A) : Term κ → A
  | .var v => g v
  | .const c => 𝔄.const c

/-- The truth of an atom under an assignment. -/
def HoldsAtom (𝔄 : Struct ν κ A) (g : Var → A) : Atom ν κ → Prop
  | .eq s t => 𝔄.val g s = 𝔄.val g t
  | .ord o s t => 𝔄.ord o (𝔄.val g s) (𝔄.val g t)
  | .rel P ts => 𝔄.rel P (ts.map (𝔄.val g))

/-- The satisfaction relation: `𝔄.Sat g φ` says that `φ` holds in `𝔄` under
the assignment `g`. -/
def Sat (𝔄 : Struct ν κ A) : (Var → A) → Formula ν κ → Prop
  | _, .verum => True
  | g, .atom a => 𝔄.HoldsAtom g a
  | g, .neg φ => ¬ 𝔄.Sat g φ
  | g, .and φ ψ => 𝔄.Sat g φ ∧ 𝔄.Sat g ψ
  | g, .or φ ψ => 𝔄.Sat g φ ∨ 𝔄.Sat g ψ
  | g, .ex v φ => ∃ a, 𝔄.Sat (Function.update g v a) φ
  | g, .all v φ => ∀ a, 𝔄.Sat (Function.update g v a) φ
  | g, .exGe n v φ =>
      ∃ s : Finset A, s.card = n ∧ ∀ a ∈ s, 𝔄.Sat (Function.update g v a) φ

/-- `𝔄 ⊨ φ`: the formula holds under every assignment. -/
def Models (𝔄 : Struct ν κ A) (φ : Formula ν κ) : Prop := ∀ g : Var → A, 𝔄.Sat g φ

end Struct

end Lax238815.Semantics
