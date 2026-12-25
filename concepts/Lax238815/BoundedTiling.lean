import Mathlib.Data.List.Basic

/-!
---
title: Bounded tiling problems
type: definition
---
A *tiling system* is a triple $(C, H, V)$, where $C$ is a finite set of
*colours* and $H$, $V$ are binary relations over $C$, the *horizontal* and the
*vertical constraints*. For $m > 0$, let $\mathbb{N}_m = \{0, \ldots, m-1\}$.
A $(C, H, V)$-*tiling* of the square grid $\mathbb{N}_m^2$ is a function
$t \colon \mathbb{N}_m^2 \to C$ such that
$\langle t(i, j), t(i+1, j) \rangle \in H$ for all $i < m-1$ and $j < m$, and
$\langle t(i, j), t(i, j+1) \rangle \in V$ for all $i < m$ and $j < m-1$.
For $0 \leq n < m$, the sequence $t(0, 0), \ldots, t(0, n-1)$ of colours in the
bottom left-hand corner is the *initial condition* of length $n$ of $t$. For a
tiling system $(C, H, V)$ and $f \colon \mathbb{N} \to \mathbb{N}$, the
*bounded tiling problem* $\mathrm{BTP}\langle C, H, V, f \rangle$ asks, given a
word $c$ over $C$, whether some $(C, H, V)$-tiling of $\mathbb{N}_{f(|c|)}^2$
has initial condition $c$.

These are the notions of Pratt-Hartmann's *Fragments of First-Order Logic*
(2023): tiling systems and tilings from Section 3.3, initial conditions and
bounded tiling problems from Section 3.5. The cell $\langle i, j \rangle$ lies
in column $i$ and row $j$, so $H$ constrains a cell and its right neighbour,
and $V$ a cell and the one above it. One deviation: the initial condition is
read here along the bottom row, as the sequence
$t(0, 0), \ldots, t(n-1, 0)$, which is how formula (3.12) in the proof of
Lemma 3.17 of that book uses it; the sequence $t(0, 0), \ldots, t(0, n-1)$ of
its definition runs up the left column. Exchanging $H$ and $V$ turns either
reading into the other. As in the book, an initial condition of length $n$
needs $n < m$, so a word $c$ with $|c| \geq f(|c|)$ is a no-instance. A tiling
is given as a function on all pairs of numbers, of which only the values
inside the grid matter. The colours form any type; the statements of the
package that use tiling systems take the finite types $\{0, \ldots, k-1\}$.
-/

namespace Lax238815.BoundedTiling

/-- A tiling system over the colours `C`: its horizontal constraints `H` and
its vertical constraints `V`. -/
structure TilingSystem (C : Type) where
  /-- `H c d`: the colour `d` may stand immediately to the right of `c`. -/
  H : C → C → Prop
  /-- `V c d`: the colour `d` may stand immediately above `c`. -/
  V : C → C → Prop

variable {C : Type}

/-- `t` is a `T`-tiling of the square grid of side `m`: horizontally and
vertically adjacent cells of the grid respect the constraints of `T`. -/
def TilingSystem.Tiles (T : TilingSystem C) (m : ℕ) (t : ℕ → ℕ → C) : Prop :=
  (∀ i j, i + 1 < m → j < m → T.H (t i j) (t (i + 1) j)) ∧
    ∀ i j, i < m → j + 1 < m → T.V (t i j) (t i (j + 1))

/-- The word `c` is the initial condition of length `|c|` of `t`: the bottom
row of `t` starts with `c`. -/
def Initial (t : ℕ → ℕ → C) (c : List C) : Prop :=
  ∀ (i : ℕ) (h : i < c.length), t i 0 = c[i]

/-- The bounded tiling problem `BTP⟨C, H, V, f⟩`: the yes-instances are the
words `c` of length less than `f(|c|)` that are the initial condition of a
`T`-tiling of the square grid of side `f(|c|)`. -/
def BTP (T : TilingSystem C) (f : ℕ → ℕ) : Set (List C) :=
  {c | c.length < f c.length ∧
    ∃ t : ℕ → ℕ → C, T.Tiles (f c.length) t ∧ Initial t c}

end Lax238815.BoundedTiling
