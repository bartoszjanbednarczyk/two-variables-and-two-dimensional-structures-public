import Mathlib.Data.Set.Card
import Lax238815.OrderedStructures

/-!
---
title: Atomic 1-types and 2-types
type: definition
---
An atomic *$1$-type* (resp. *$2$-type*) over a signature $\sigma$ is a maximal
set of $\sigma$-literals in $x$ (resp. in $x, y$, containing $x \neq y$)
satisfiable in an ordered structure. Those over the *signature* of $\varphi$,
that is, $\mathrm{O}$ and the symbols of $\varphi$, are collected in
$\boldsymbol{\alpha}_{\varphi}$ and $\boldsymbol{\beta}_{\varphi}$. Every
element $a$ of a structure $\mathfrak{A}$ *realises* a unique $1$-type
$\mathrm{tp}^{\mathfrak{A}}(a)$, and every two distinct elements $a, b$ a
unique $2$-type $\mathrm{tp}^{\mathfrak{A}}(a, b)$.

A maximal set of literals is given by the set of the atoms that it contains
positively; so $\mathrm{tp}^{\mathfrak{A}}(a)$ is the set of the atoms in $x$
over the signature of $\varphi$ that hold at $a$, and likewise for pairs. A
type is satisfiable in an ordered structure exactly when it is realised in a
finite ordered structure, so $\boldsymbol{\alpha}_{\varphi}$ and
$\boldsymbol{\beta}_{\varphi}$ are the sets of the types realised there. The
paper identifies a type with the conjunction of its literals; a type is not
turned into a formula here, and that a type entails a quantifier-free formula
is stated where it is used, as the truth of the formula at the elements that
realise the type. The sets $\mathrm{tp}^{\mathfrak{A}}(a)$ and
$\mathrm{tp}^{\mathfrak{A}}(a, b)$ are defined for every structure. A
distinguished symbol belongs to the signature of $\varphi$ only if it is in
$\mathrm{O}$; for an $\mathrm{FO}^2[\mathrm{O}]$-sentence this is no restriction.
-/

namespace Lax238815.Types

open Lax238815.Syntax Lax238815.Semantics Lax238815.OrderedStructures

variable {ν κ A : Type}

/-- The symbol of an atom belongs to the signature of `φ`: equality always
does, a distinguished symbol if it is in `O`, and a predicate symbol if it
occurs in `φ` with this arity. -/
def SymbolInSig (O : Set OrdSym) (φ : Formula ν κ) : Atom ν κ → Prop
  | .eq _ _ => True
  | .ord o _ _ => o ∈ O
  | .rel P ts => (P, ts.length) ∈ φ.preds

/-- The atoms over the signature of `φ` whose variables are among `V`. -/
def sigAtoms (O : Set OrdSym) (φ : Formula ν κ) (V : Set Var) : Set (Atom ν κ) :=
  {a | SymbolInSig O φ a ∧ a.consts ⊆ φ.consts ∧ a.vars ⊆ V}

/-- `tp^𝔄(a)`: the atoms in `x` over the signature of `φ` that hold at `a`. -/
def tp1 (O : Set OrdSym) (φ : Formula ν κ) (𝔄 : Struct ν κ A) (a : A) : Set (Atom ν κ) :=
  {α | α ∈ sigAtoms O φ {Var.x} ∧ 𝔄.HoldsAtom (asg a a) α}

/-- `tp^𝔄(a, b)`: the atoms in `x, y` over the signature of `φ` that hold at
the pair `a, b`. It is used for distinct `a` and `b`. -/
def tp2 (O : Set OrdSym) (φ : Formula ν κ) (𝔄 : Struct ν κ A) (a b : A) :
    Set (Atom ν κ) :=
  {α | α ∈ sigAtoms O φ Set.univ ∧ 𝔄.HoldsAtom (asg a b) α}

/-- `α_φ`: the `1`-types over the signature of `φ`, that is, those realised in
finite ordered structures. -/
def oneTypes (O : Set OrdSym) (φ : Formula ν κ) : Set (Set (Atom ν κ)) :=
  {τ | ∃ (A : Type) (_ : Finite A) (_ : Nonempty A) (𝔄 : Struct ν κ A) (a : A),
    Ordered O 𝔄 ∧ τ = tp1 O φ 𝔄 a}

/-- `β_φ`: the `2`-types over the signature of `φ`, that is, those realised by
pairs of distinct elements of finite ordered structures. -/
def twoTypes (O : Set OrdSym) (φ : Formula ν κ) : Set (Set (Atom ν κ)) :=
  {τ | ∃ (A : Type) (_ : Finite A) (_ : Nonempty A) (𝔄 : Struct ν κ A) (a b : A),
    Ordered O 𝔄 ∧ a ≠ b ∧ τ = tp2 O φ 𝔄 a b}

end Lax238815.Types
