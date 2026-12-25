import Lax238815.Types
import Lax238815.ScottNormalForm

/-!
---
title: The number of types of a sentence in Scott normal form
type: observation
---
For $\varphi$ in Scott normal form, the sizes of
$\boldsymbol{\alpha}_{\varphi}$ and $\boldsymbol{\beta}_{\varphi}$ are
exponential in $|\varphi|$.

Exponential is read as an upper bound: both sets are finite and have at most
$2^{O(|\varphi|)}$ elements. The set $\mathrm{O}$ of distinguished symbols is
finite, and the constant of $O(\cdot)$ is chosen after $\mathrm{O}$, but before
the sentence and its auxiliary symbols.
-/

namespace Lax238815.TypeCount

open Lax238815.Syntax Lax238815.Types Lax238815.ScottNormalForm

/-- The sets of `1`-types and of `2`-types of a sentence in Scott normal form
are finite, of size exponential in the size of the sentence. -/
axiom type_count (O : Set OrdSym) (hO : O.Finite) :
    ∃ c : ℕ, ∀ {ν κ : Type} (φ : Formula ν κ), InNormalForm O φ →
      (oneTypes O φ).Finite ∧ (oneTypes O φ).ncard ≤ 2 ^ (c * φ.size) ∧
      (twoTypes O φ).Finite ∧ (twoTypes O φ).ncard ≤ 2 ^ (c * φ.size)

end Lax238815.TypeCount
