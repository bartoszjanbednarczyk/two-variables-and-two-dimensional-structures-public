import Lax238815.Semantics

/-!
---
title: Configuration trees
type: definition
---
Fix $\mathrm{N}$. The $\mathrm{N}$-configuration tree arises from the full
binary tree of height $2^{\mathrm{N}} - 1$ by replacing each node $w$ with a
*configuration* of $2^{\mathrm{N}}$ *cells* $ww'$, where
$w' \in \{0, 1\}^{\mathrm{N}}$. The cell $ww'$ has *depth* $|w|$ and
*position* $p$, the number written $w'$ in binary; it is the *first* cell of
its configuration if $p = 0$, the *last* one if $p = 2^{\mathrm{N}} - 1$, and,
if $p > 0$, the *next* cell after the one of position $p - 1$. The
configurations $w0$ and $w1$ are the left and the right *child* of $w$, and the
*root* configuration is the one with $w$ empty.

Let $\sigma_{\mathrm{enc}} = \{\mathrm{D}_0, \ldots, \mathrm{D}_{\mathrm{N}-1},
\mathrm{C}_0, \ldots, \mathrm{C}_{\mathrm{N}-1}, \mathrm{L},
\downarrow^{+}\}$, with $\downarrow^{+}$ binary and the rest unary. The
*$\mathrm{N}$-configuration tree* is the $\sigma_{\mathrm{enc}}$-structure
$\mathfrak{A}$ with domain $A$ of all $ww' \in \{0, 1\}^*$ with
$|w| < 2^{\mathrm{N}}$ and $|w'| = \mathrm{N}$, where, numbering bits from $0$,
most significant first:

- $ww' \in \mathrm{D}_i^{\mathfrak{A}}$ if and only if the $i$-th bit of the
  depth of $ww'$ is $1$;
- $ww' \in \mathrm{C}_i^{\mathfrak{A}}$ if and only if the $i$-th bit of the
  position of $ww'$ is $1$;
- $ww' \in \mathrm{L}^{\mathfrak{A}}$ if and only if $w$ ends with $0$;
- $vv' \downarrow^{+} ww'$ holds if and only if $v$ is a proper prefix of $w$,
  or $v = w$ and $v' <_{\mathrm{lex}} w'$.

A cell is the pair of the words $w$ and $w'$; of the words for cells and
configurations, only depth and position are defined. The predicate names are
those of $\sigma_{\mathrm{enc}}$, for all $\mathrm{N}$ at once, and the names
of further unary predicates, which are indexed by an arbitrary type. In the
tree, a name outside $\sigma_{\mathrm{enc}}$ or at another arity holds of
nothing, and so do the distinguished symbols. Also
defined here are *expansions*, which the paper introduces for the configuration
tree when it turns to runs: an expansion of a $\sigma_{\mathrm{enc}}$-structure
is that structure with further unary predicates added.
-/

namespace Lax238815.ConfigurationTree

open Lax238815.Syntax Lax238815.Semantics

/-- The predicate names: `Dᵢ`, `Cᵢ`, `L` and `↓⁺` of `σ_enc`, and the names
`aux p` of further unary predicates. -/
inductive Name (α : Type)
  | D (i : ℕ)
  | C (i : ℕ)
  | L
  | desc
  | aux (p : α)

/-- The unary predicates of `σ_enc`: `Dᵢ` and `Cᵢ` for `i < N`, and `L`. -/
def IsEncUnary {α : Type} (N : ℕ) : Name α → Prop
  | .D i => i < N
  | .C i => i < N
  | .L => True
  | .desc => False
  | .aux _ => False

/-- The signature `σ_enc`: its unary predicates and the binary `↓⁺`. -/
def sigEnc {α : Type} (N : ℕ) : Set (Name α × ℕ) :=
  {s | (IsEncUnary N s.1 ∧ s.2 = 1) ∨ s = (.desc, 2)}

/-- The signature of the further unary predicates. -/
def sigAux {α : Type} : Set (Name α × ℕ) :=
  {s | ∃ p, s = (.aux p, 1)}

/-- A cell `w·w'` of the `N`-configuration tree: `|w| < 2^N` and `|w'| = N`. -/
structure Cell (N : ℕ) where
  /-- The word `w`: the configuration of the cell. -/
  w : List Bool
  /-- The word `w'`: the position of the cell, in binary. -/
  w' : List Bool
  /-- `|w| < 2^N`. -/
  hw : w.length < 2 ^ N
  /-- `|w'| = N`. -/
  hw' : w'.length = N

/-- The number written by a word in binary, most significant bit first. -/
def binValue (l : List Bool) : ℕ := l.foldl (fun n b => 2 * n + b.toNat) 0

/-- The `i`-th of the `N` bits of `n`, numbered from `0`, most significant
first. -/
def msbBit (N i n : ℕ) : Bool := n.testBit (N - 1 - i)

namespace Cell

variable {N : ℕ}

/-- The depth of the cell `w·w'`: the length of `w`. -/
def depth (c : Cell N) : ℕ := c.w.length

/-- The position of the cell `w·w'`: the number written `w'` in binary. -/
def position (c : Cell N) : ℕ := binValue c.w'

end Cell

/-- The `N`-configuration tree. -/
def configTree (N : ℕ) : Struct (Name Empty) Empty (Cell N) where
  rel
    | .D i, [c] => i < N ∧ msbBit N i c.depth = true
    | .C i, [c] => i < N ∧ msbBit N i c.position = true
    | .L, [c] => c.w.getLast? = some false
    | .desc, [c, c'] =>
        (c.w <+: c'.w ∧ c.w ≠ c'.w) ∨ (c.w = c'.w ∧ List.Lex (· < ·) c.w' c'.w')
    | _, _ => False
  const := fun e => nomatch e
  ord := fun _ _ _ => False

/-- The expansion of a `σ_enc`-structure by the unary predicates `P`. -/
def expandBy {α B : Type} (𝔅 : Struct (Name Empty) Empty B) (P : α → B → Prop) :
    Struct (Name α) Empty B where
  rel
    | .D i, ts => 𝔅.rel (.D i) ts
    | .C i, ts => 𝔅.rel (.C i) ts
    | .L, ts => 𝔅.rel .L ts
    | .desc, ts => 𝔅.rel .desc ts
    | .aux p, [b] => P p b
    | .aux _, _ => False
  const := 𝔅.const
  ord := 𝔅.ord

end Lax238815.ConfigurationTree
