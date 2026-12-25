import Lax238815.ProcessingLine

/-!
---
title: The lines of a model
type: definition
---
In the setting of Section 6, $\varphi$ is an
$\mathrm{FO}^2[\{\preceq_1, \preceq_2, \mathrm{S}_2\}]$-sentence in Scott
normal form, with universal conjunct $\chi$ and existential conjuncts
$\chi_1, \ldots, \chi_m$.
Let $\mathfrak{A} \models \varphi$. A *witnessing set* of $a \in A$ is a set
$U \subseteq A \setminus \{a\}$ such that, for every $t \leq m$, some
$w \in U$ satisfies $\mathfrak{A} \models \chi_t[a, w]$. Without loss of
generality, we assume that each $w \in U$ serves some demand. For every $a$,
we fix a witnessing set $\mathrm{wst}^{\mathfrak{A}}(a)$ of size at most $m$,
and call its elements *the witnesses* of $a$.

Now fix $a \in A$. An element $b$ is *below* the line of $a$ if
$b \preceq_2 a$, and *above* it otherwise. Note that $a$ itself lies below its
line, whilst its $\mathrm{S}_2$-successor, if any, lies above it. We collect
the elements below and above the line in $A_a^{\downarrow}$ and
$A_a^{\uparrow}$. For $\delta \in \{\downarrow, \uparrow\}$ write
$A_a^{\delta}(\alpha)$ for the elements of $1$-type $\alpha$ in
$A_a^{\delta}$, with types taken in $\mathfrak{A}$. For all $\alpha$, $\delta$
and $\eta \in \{\min, \max\}$, let
$B_a^{\delta,\eta}(\alpha) = \eta(A_a^{\delta}(\alpha))$, with extrema taken in
$\mathfrak{A}$; let $B_a^{\delta,\eta}$ be their union over $\alpha$, and $B_a$
the union over $\delta$ and $\eta$. Write $\bar{\delta}$ for the direction
opposite to $\delta$. The *exceptional* sets are
$C_a^{\delta,\times} = \{b \in A_a^{\bar{\delta}} \mid
\mathrm{wst}^{\mathfrak{A}}(b) \cap (A_a^{\delta} \setminus B_a) \neq
\emptyset\}$ and
$C_a^{\delta,\mathrm{wst}} = \bigl(\bigcup_{b \in C_a^{\delta,\times}}
\mathrm{wst}^{\mathfrak{A}}(b)\bigr) \cap (A_a^{\delta} \setminus B_a)$, and
$C_a$ is the union of the four sets. Informally, the elements in
$C_a^{\delta,\times}$ are those whose chosen witnesses across the line, on the
side $\delta$, cannot all be found among the extrema in $B_a$. The set
$C_a^{\delta,\mathrm{wst}}$ collects these exceptional witnesses. So
$B_a^{\downarrow,\min}(\alpha)$ holds the $m+1$ leftmost elements of $1$-type
$\alpha$ below the line, and $C_a^{\downarrow,\times}$ holds the elements above
the line that have a witness $w \notin B_a$ below it. Let $P_a$ be the union
of $\{a\}$, its
$\mathrm{S}_2$-neighbours, $\mathrm{wst}^{\mathfrak{A}}(a)$, $B_a$ and $C_a$.
The *processing line* $\mathrm{pl}^{\mathfrak{A}}(a)$ of $a$ is the
substructure of $\mathfrak{A}$ induced by $P_a$, equipped with the
distinguished element $a$, the sets $B_a^{\delta,\eta}$, and the partial
witness sets $\mathrm{wst}^{\mathfrak{A}}(b) \cap P_a$.

A model here is an ordered structure satisfying $\varphi$ together with its
fixed witnessing sets. That the domain is finite and non-empty, and that
$\chi$ and $\chi_1, \ldots, \chi_m$ are the conjuncts of a sentence in Scott
normal form, are hypotheses of the results that use it. That each witness
serves some demand is a clause of the model; that every finite ordered structure
satisfying $\varphi$ has such witnessing sets is not stated. A line keeps the
whole structure $\mathfrak{A}$ and records $P_a$ as its domain. The remark on $a$
and its $\mathrm{S}_2$-successor, the two informal sentences and the sentence
starting with "So" have no statement.
-/

namespace Lax238815.LinesOfModel

open Lax238815.Syntax Lax238815.Semantics Lax238815.OrderedStructures
open Lax238815.Types Lax238815.ScottNormalForm Lax238815.ProcessingLine

variable {ν κ : Type}

/-- A model of the sentence `∀x∀y χ ∧ ⋀ᵢ ∀x∃y (x ≠ y ∧ χᵢ)` built from `χ`
and `χ₁, …, χₘ`: an ordered structure satisfying it, with a fixed witnessing
set of size at most `m` for every element. -/
structure Model {m : ℕ} (χ : Formula ν κ) (χs : Fin m → Formula ν κ) (A : Type) where
  /-- The underlying structure. -/
  str : Struct ν κ A
  /-- The structure is ordered. -/
  ordered : Ordered O str
  /-- The structure satisfies the sentence. -/
  models : str.Models (scott χ χs)
  /-- The fixed witnessing set `wst^𝔄(a)` of every element. -/
  wst : A → Set A
  /-- `wst^𝔄(a) ⊆ A ∖ {a}`. -/
  wst_ne : ∀ a, a ∉ wst a
  /-- Every demand of `a` is served by some witness. -/
  wst_serves : ∀ a (t : Fin m), ∃ w ∈ wst a, str.Sat (asg a w) (χs t)
  /-- Every witness of `a` serves some demand. -/
  wst_used : ∀ a, ∀ w ∈ wst a, ∃ t : Fin m, str.Sat (asg a w) (χs t)
  /-- At most `m` witnesses. -/
  wst_card : ∀ a, (wst a).ncard ≤ m

/-- The direction opposite to `δ`. -/
def opp : Side → Side
  | .below => .above
  | .above => .below

namespace Model

variable {m : ℕ} {χ : Formula ν κ} {χs : Fin m → Formula ν κ} {A : Type}
variable (𝔄 : Model χ χs A)

/-- `A_a^δ`: the elements below the line of `a`, that is, with `b ⪯₂ a`, and
the elements above it, that is, all others. -/
def side (a : A) : Side → Set A
  | .below => {b | 𝔄.str.ord (.le 2) b a}
  | .above => {b | ¬ 𝔄.str.ord (.le 2) b a}

/-- `X(α)`: the elements of `X` of `1`-type `α` in `𝔄`. -/
def ofType (α : Set (Atom ν κ)) (X : Set A) : Set A :=
  {b | b ∈ X ∧ tp1 O (scott χ χs) 𝔄.str b = α}

/-- `B_a^{δ,η}`: the union over `α` of `η(A_a^δ(α))`, with extrema taken in
`𝔄`. -/
def B (a : A) (δ : Side) (η : Extreme) : Set A :=
  {b | ∃ α ∈ oneTypes O (scott χ χs),
    b ∈ extremal (𝔄.str.ord (.le 1)) (m + 1) η (𝔄.ofType α (𝔄.side a δ))}

/-- `B_a`: the union of the four sets `B_a^{δ,η}`. -/
def Ball (a : A) : Set A := {b | ∃ δ η, b ∈ 𝔄.B a δ η}

/-- `C_a^{δ,×}`: the elements on the side opposite to `δ` with a witness on
the side `δ` outside `B_a`. -/
def Ccross (a : A) (δ : Side) : Set A :=
  {b | b ∈ 𝔄.side a (opp δ) ∧ (𝔄.wst b ∩ (𝔄.side a δ \ 𝔄.Ball a)).Nonempty}

/-- `C_a^{δ,wst}`: the witnesses of the elements of `C_a^{δ,×}` that lie on
the side `δ` outside `B_a`. -/
def Cwst (a : A) (δ : Side) : Set A :=
  {w | (∃ b ∈ 𝔄.Ccross a δ, w ∈ 𝔄.wst b) ∧ w ∈ 𝔄.side a δ \ 𝔄.Ball a}

/-- `C_a`: the union of the four exceptional sets. -/
def Call (a : A) : Set A := {b | ∃ δ, b ∈ 𝔄.Ccross a δ ∨ b ∈ 𝔄.Cwst a δ}

/-- `P_a`: the element `a`, its `S₂`-neighbours, its witnesses, and the
elements of `B_a` and `C_a`. -/
def P (a : A) : Set A :=
  {b | b = a ∨ 𝔄.str.ord (.succ 2) a b ∨ 𝔄.str.ord (.succ 2) b a ∨
    b ∈ 𝔄.wst a ∨ b ∈ 𝔄.Ball a ∨ b ∈ 𝔄.Call a}

/-- `pl^𝔄(a)`: the processing line of `a`. -/
def lineOf (a : A) : Line ν κ A where
  str := 𝔄.str
  dom := 𝔄.P a
  a := a
  B := 𝔄.B a
  wst := fun b => 𝔄.wst b ∩ 𝔄.P a

end Model

end Lax238815.LinesOfModel
