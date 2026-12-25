import Lax238815.Types
import Lax238815.ScottNormalForm

/-!
---
title: Processing lines
type: definition
---
In the setting of Section 6, $\varphi$ is an
$\mathrm{FO}^2[\{\preceq_1, \preceq_2, \mathrm{S}_2\}]$-sentence in Scott
normal form, with universal conjunct $\chi$ and existential conjuncts
$\chi_1, \ldots, \chi_m$. Given a finite structure $\lambda$ with domain $P$
and linear orders $\preceq_1, \preceq_2$, and an element $a \in P$, we split
$P$ into $P^{\downarrow} = \{b \in P \mid \lambda \models b \preceq_2 a\}$ and
$P^{\uparrow} = \{b \in P \mid \lambda \models a \prec_2 b\}$. For
$X \subseteq P$, the sets $\min(X)$ and $\max(X)$ consist of the $m+1$ leftmost
and the $m+1$ rightmost elements of $X$, respectively, or all of $X$ if it is
smaller; and $X(\alpha) = \{b \in X \mid \mathrm{tp}^{\lambda}(b) = \alpha\}$
for $\alpha \in \boldsymbol{\alpha}_{\varphi}$.

A *processing line* is a finite structure $\lambda$ over the signature of
$\varphi$, with domain $P$, equipped with a *distinguished element* $a \in P$,
with sets $B^{\delta,\eta} \subseteq P$ for
$\delta \in \{\downarrow, \uparrow\}$ and $\eta \in \{\min, \max\}$, whose
union we call $B$, and, for every $b \in P$, with a *partial witness set*
$\mathrm{wst}^{\lambda}(b) \subseteq P \setminus \{b\}$ of at most $m$
*recorded witnesses* of $b$, such that:

- **(L1) Local validity.** Both $\preceq_1$ and $\preceq_2$ are linear orders,
  every realised $1$-type entails $\chi(x, x)$, and every realised $2$-type
  entails $\chi(x, y)$. Every $\mathrm{S}_2$-edge points to the immediate
  successor in the local $\preceq_2$-order, but elements need not have an
  $\mathrm{S}_2$-successor or $\mathrm{S}_2$-predecessor.
- **(L2) Extremal elements.**
  $B^{\delta,\eta}(\alpha) = \eta(P^{\delta}(\alpha))$ for all $\alpha$,
  $\delta$ and $\eta$ (read as an operator).
- **(L3) Witnesses at the distinguished element.** At the distinguished
  element all demands are served: for every $t \leq m$, some
  $w \in \mathrm{wst}^{\lambda}(a)$ satisfies $\lambda \models \chi_t[a, w]$.

The elements of lines are taken from a common universe of names, so that lines
can share elements: a line is a structure on the whole universe together with
its domain $P$, and only the part on $P$ matters. That a type entails a
quantifier-free formula is stated as the truth of the formula at the elements
realising the type. That $\chi$ and $\chi_1, \ldots, \chi_m$ are the conjuncts
of a sentence in Scott normal form is not part of the definition, but a
hypothesis of the results that use it. The union $B$ of the sets
$B^{\delta,\eta}$ is notation only and is not defined here.
-/

namespace Lax238815.ProcessingLine

open Lax238815.Syntax Lax238815.Semantics Lax238815.OrderedStructures
open Lax238815.Types Lax238815.ScottNormalForm

/-- The distinguished symbols with which Section 6 works after exchanging the
two orders: `⪯₁`, `⪯₂` and `S₂`. Its theorem is about `⪯₁`, `S₁` and `⪯₂`. -/
def O : Set OrdSym := {OrdSym.le 1, OrdSym.le 2, OrdSym.succ 2}

/-- The two sides `↓` (below, processed) and `↑` (above, to be processed) of a
line. -/
inductive Side
  | below
  | above

/-- The two kinds of extremal elements: `min` (leftmost) and `max`
(rightmost). -/
inductive Extreme
  | min
  | max

variable {ν κ U : Type}

/-- `le` is a linear order on the set `X`. -/
structure IsLinOrdOn (X : Set U) (le : U → U → Prop) : Prop where
  /-- Reflexivity. -/
  refl : ∀ a ∈ X, le a a
  /-- Antisymmetry. -/
  antisymm : ∀ a ∈ X, ∀ b ∈ X, le a b → le b a → a = b
  /-- Transitivity. -/
  trans : ∀ a ∈ X, ∀ b ∈ X, ∀ c ∈ X, le a b → le b c → le a c
  /-- Totality. -/
  total : ∀ a ∈ X, ∀ b ∈ X, le a b ∨ le b a

/-- `min(X)` and `max(X)`, read as operators: the `k` leftmost, respectively
rightmost, elements of `X` in the order `le`, or all of `X` if it is smaller.
An element is among the `k` leftmost if fewer than `k` elements of `X` lie
strictly to its left. -/
def extremal (le : U → U → Prop) (k : ℕ) : Extreme → Set U → Set U
  | .min, X => {b | b ∈ X ∧ {c | c ∈ X ∧ strict le c b}.ncard < k}
  | .max, X => {b | b ∈ X ∧ {c | c ∈ X ∧ strict le b c}.ncard < k}

/-- The data of a line: a structure on the universe of names, the domain `P`,
the distinguished element, the sets `B^{δ,η}`, and the partial witness
sets. -/
structure Line (ν κ U : Type) where
  /-- The structure `λ`; only its part on the domain matters. -/
  str : Struct ν κ U
  /-- The domain `P`. -/
  dom : Set U
  /-- The distinguished element `a`. -/
  a : U
  /-- The sets `B^{δ,η}`. -/
  B : Side → Extreme → Set U
  /-- The partial witness sets `wst^λ(b)`. -/
  wst : U → Set U

namespace Line

variable (ℓ : Line ν κ U)

/-- `P^↓`: the elements of the line below it, the distinguished element
included. -/
def below : Set U := {b | b ∈ ℓ.dom ∧ ℓ.str.ord (.le 2) b ℓ.a}

/-- `P^↑`: the elements of the line above it. -/
def above : Set U := {b | b ∈ ℓ.dom ∧ strict (ℓ.str.ord (.le 2)) ℓ.a b}

/-- `P^δ`. -/
def side : Side → Set U
  | .below => ℓ.below
  | .above => ℓ.above

/-- `X(α)`: the elements of `X` whose `1`-type in the line is `α`. -/
def ofType (φ : Formula ν κ) (α : Set (Atom ν κ)) (X : Set U) : Set U :=
  {b | b ∈ X ∧ tp1 O φ ℓ.str b = α}

/-- `min(X)` and `max(X)` for `k` elements, taken in the order `⪯₁` of the
line. -/
def extreme (k : ℕ) (η : Extreme) (X : Set U) : Set U :=
  extremal (ℓ.str.ord (.le 1)) k η X

end Line

/-- A processing line for the sentence in Scott normal form with conjuncts `χ`
and `χ₁, …, χₘ`. -/
structure IsProcessingLine {m : ℕ} (χ : Formula ν κ) (χs : Fin m → Formula ν κ)
    (ℓ : Line ν κ U) : Prop where
  /-- The line is finite. -/
  finite : ℓ.dom.Finite
  /-- The distinguished element belongs to the line. -/
  a_mem : ℓ.a ∈ ℓ.dom
  /-- `B^{δ,η} ⊆ P`. -/
  B_sub : ∀ δ η, ℓ.B δ η ⊆ ℓ.dom
  /-- `wst^λ(b) ⊆ P ∖ {b}`. -/
  wst_sub : ∀ b ∈ ℓ.dom, ℓ.wst b ⊆ ℓ.dom \ {b}
  /-- At most `m` recorded witnesses. -/
  wst_card : ∀ b ∈ ℓ.dom, (ℓ.wst b).ncard ≤ m
  /-- (L1): `⪯₁` is a linear order. -/
  L1_le₁ : IsLinOrdOn ℓ.dom (ℓ.str.ord (.le 1))
  /-- (L1): `⪯₂` is a linear order. -/
  L1_le₂ : IsLinOrdOn ℓ.dom (ℓ.str.ord (.le 2))
  /-- (L1): every realised `1`-type entails `χ(x, x)`. -/
  L1_one : ∀ b ∈ ℓ.dom, ℓ.str.Sat (asg b b) χ
  /-- (L1): every realised `2`-type entails `χ(x, y)`. -/
  L1_two : ∀ b ∈ ℓ.dom, ∀ c ∈ ℓ.dom, b ≠ c → ℓ.str.Sat (asg b c) χ
  /-- (L1): every `S₂`-edge points to the immediate successor in the local
  `⪯₂`-order. -/
  L1_succ : ∀ b ∈ ℓ.dom, ∀ c ∈ ℓ.dom, ℓ.str.ord (.succ 2) b c →
    strict (ℓ.str.ord (.le 2)) b c ∧
      ¬ ∃ d ∈ ℓ.dom, strict (ℓ.str.ord (.le 2)) b d ∧ strict (ℓ.str.ord (.le 2)) d c
  /-- (L2): `B^{δ,η}(α) = η(P^δ(α))`. -/
  L2 : ∀ α ∈ oneTypes O (scott χ χs), ∀ δ η,
    ℓ.ofType (scott χ χs) α (ℓ.B δ η) =
      ℓ.extreme (m + 1) η (ℓ.ofType (scott χ χs) α (ℓ.side δ))
  /-- (L3): at the distinguished element all demands are served. -/
  L3 : ∀ t : Fin m, ∃ w ∈ ℓ.wst ℓ.a, ℓ.str.Sat (asg ℓ.a w) (χs t)

end Lax238815.ProcessingLine
