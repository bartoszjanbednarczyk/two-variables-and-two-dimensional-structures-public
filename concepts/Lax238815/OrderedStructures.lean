import Lax238815.Semantics

/-!
---
title: Ordered structures and finite satisfiability
type: definition
---
A structure is *ordered* if it interprets every $\preceq_i \in \mathrm{O}$ as a
linear order and every $\mathrm{S}_i \in \mathrm{O}$ as the successor relation
of some linear order $\preceq_i$ on its domain, namely of $\preceq_i$ itself
whenever $\preceq_i \in \mathrm{O}$; we identify symbols with their
interpretations. Distinct elements $a, b$ are $\preceq_i$-*close* if
$\mathrm{S}_i(a, b)$ or $\mathrm{S}_i(b, a)$, and $\preceq_i$-*remote*
otherwise; they are *close* if they are $\preceq_i$-close for some $i$ with
$\mathrm{S}_i \in \mathrm{O}$, and *remote* otherwise. If $\mathrm{O}$
contains $\mathrm{S}_i$ but not $\preceq_i$, we speak of
$\mathrm{S}_i$-closeness. An ordered structure with two linear orders is
visualised as a set of points in the plane, with $\preceq_1$ ordering them
along the $x$-axis and $\preceq_2$ along the $y$-axis. Thus $a$ is to the
*left* (resp. *right*) of $b$ if $a \prec_1 b$ (resp. $b \prec_1 a$) and
*below* (resp. *above*) it if $a \prec_2 b$ (resp. $b \prec_2 a$), whence
*leftmost*, *rightmost*, *topmost* and *bottommost* elements. Further, $b$
sits *directly above* $a$ if $a \prec_2 b$ and no element lies strictly
between them, and a $2$-type *places $y$ to the right* (resp. *left*) *of $x$*
if it contains $x \preceq_1 y$ (resp. $y \preceq_1 x$).

Here $\mathrm{O}$ is any set of distinguished symbols. A linear order is a
reflexive, antisymmetric, transitive and total relation, its strict part
$\prec$ holds of $a, b$ if $a \preceq b$ and not $b \preceq a$, and its
successor relation holds of $a, b$ if $a \prec b$ and no element lies strictly
between them. If $\mathrm{S}_i \in \mathrm{O}$ but
$\preceq_i \notin \mathrm{O}$, the order that induces $\mathrm{S}_i$ only has
to exist, and the interpretation of the symbol $\preceq_i$ is not constrained.
Of the closeness notions, only close and remote are defined. The words of the
plane for elements (left, right, below, above, leftmost, rightmost, topmost,
bottommost, directly above) are not defined here: the statements that use them
spell them out, except that bottommost and topmost are defined with the models
of Section 3. The one word of the plane defined here is that a $2$-type places
$y$ to the right or to the left of $x$; a $2$-type is given as a set of atoms.
That a sentence has a *finite ordered model*, the notion behind the finite
satisfiability problem of the paragraph on decision problems, means a model on
a finite non-empty domain that is ordered; the sentence need not be in
$\mathrm{FO}^2[\mathrm{O}]$.
-/

namespace Lax238815.OrderedStructures

open Lax238815.Syntax Lax238815.Semantics

variable {ν κ A : Type}

/-- A (non-strict) linear order on `A`. -/
structure IsLinOrd (le : A → A → Prop) : Prop where
  /-- Reflexivity. -/
  refl : ∀ a, le a a
  /-- Antisymmetry. -/
  antisymm : ∀ a b, le a b → le b a → a = b
  /-- Transitivity. -/
  trans : ∀ a b c, le a b → le b c → le a c
  /-- Totality. -/
  total : ∀ a b, le a b ∨ le b a

/-- The strict part `≺` of `⪯`. -/
def strict (le : A → A → Prop) (a b : A) : Prop := le a b ∧ ¬ le b a

/-- The successor relation of `⪯`: `b` is strictly above `a`, and no element
lies strictly between them. -/
def succOf (le : A → A → Prop) (a b : A) : Prop :=
  strict le a b ∧ ¬ ∃ c, strict le a c ∧ strict le c b

/-- A structure is ordered, with respect to the set `O` of distinguished
symbols: every `⪯ᵢ ∈ O` is a linear order, and every `Sᵢ ∈ O` is the successor
relation of some linear order on the domain, namely of `⪯ᵢ` if `⪯ᵢ ∈ O`. -/
def Ordered (O : Set OrdSym) (𝔄 : Struct ν κ A) : Prop :=
  (∀ i, OrdSym.le i ∈ O → IsLinOrd (𝔄.ord (.le i))) ∧
  (∀ i, OrdSym.succ i ∈ O → ∃ le : A → A → Prop,
    IsLinOrd le ∧ 𝔄.ord (.succ i) = succOf le ∧
      (OrdSym.le i ∈ O → le = 𝔄.ord (.le i)))

/-- Distinct elements are close if `Sᵢ` relates them, in one direction or the
other, for some `Sᵢ ∈ O`. -/
def Close (O : Set OrdSym) (𝔄 : Struct ν κ A) (a b : A) : Prop :=
  a ≠ b ∧ ∃ i, OrdSym.succ i ∈ O ∧ (𝔄.ord (.succ i) a b ∨ 𝔄.ord (.succ i) b a)

/-- Distinct elements are remote if they are not close. -/
def Remote (O : Set OrdSym) (𝔄 : Struct ν κ A) (a b : A) : Prop :=
  a ≠ b ∧ ¬ Close O 𝔄 a b

/-- `φ` has a finite ordered model. -/
def FinSat (O : Set OrdSym) (φ : Formula ν κ) : Prop :=
  ∃ (A : Type) (_ : Finite A) (_ : Nonempty A) (𝔄 : Struct ν κ A),
    Ordered O 𝔄 ∧ 𝔄.Models φ

/-- A `2`-type places `y` to the right of `x` if it contains `x ⪯₁ y`. -/
def PlacesRight (τ : Set (Atom ν κ)) : Prop :=
  Atom.ord (.le 1) Term.x Term.y ∈ τ

/-- A `2`-type places `y` to the left of `x` if it contains `y ⪯₁ x`. -/
def PlacesLeft (τ : Set (Atom ν κ)) : Prop :=
  Atom.ord (.le 1) Term.y Term.x ∈ τ

end Lax238815.OrderedStructures
