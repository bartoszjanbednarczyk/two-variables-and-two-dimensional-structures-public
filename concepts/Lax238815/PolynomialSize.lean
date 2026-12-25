import Lax238815.TreeFormula

/-!
---
title: The comparisons are quantifier-free and of polynomial size
type: claim
---
For fixed $\ell < 2^{\mathrm{N}}$, the comparisons $\mathrm{D}(x) = \ell$,
$\mathrm{C}(x) = \ell$, $\mathrm{C}(x) \geq \ell$,
$\mathrm{D}(x) = \mathrm{D}(y)$, $\mathrm{C}(x) = \mathrm{C}(y)$,
$\mathrm{D}(y) = \mathrm{D}(x) + 1$ and $\mathrm{C}(y) = \mathrm{C}(x) + 1$ of
the depths and positions encoded at $x$ and $y$ are expressible by
quantifier-free formulas of size polynomial in $\mathrm{N}$.

The claim is stated for the formulas that are used for these comparisons: they
are quantifier-free, their sizes are at most $c \cdot (\mathrm{N} + 1)^d$ for
constants $c$ and $d$ that do not depend on $\mathrm{N}$, on $\ell$ or on the
further unary predicates of the signature, and they express the comparisons.
The latter is meant in every structure, finite or not, under every assignment,
and with arbitrary terms in place of $x$ and $y$: the number encoded at an
element by $\mathrm{B}_0, \ldots, \mathrm{B}_{\mathrm{N}-1}$, for $\mathrm{B}$
being $\mathrm{D}$ or $\mathrm{C}$, is the number below $2^{\mathrm{N}}$ whose
$i$-th bit, numbering from $0$, most significant first, is $1$ if and only if
the element satisfies $\mathrm{B}_i$.
-/

namespace Lax238815.PolynomialSize

open Lax238815.Syntax Lax238815.Semantics Lax238815.ConfigurationTree
open Lax238815.TreeFormula

/-- `v` is the number encoded at `a` by the bits `B₀, …, B_{N-1}`: it is below
`2^N`, and its `i`-th bit, most significant first, is `1` if and only if `a`
satisfies `Bᵢ`. -/
def Encoded {α A : Type} (N : ℕ) (B : ℕ → Name α) (𝔅 : Struct (Name α) Empty A)
    (a : A) (v : ℕ) : Prop :=
  v < 2 ^ N ∧ ∀ i < N, 𝔅.rel (B i) [a] ↔ msbBit N i v = true

/-- The formulas for the comparisons `B(s) = ℓ`, `C(s) ≥ ℓ`, `B(s) = B(t)` and
`B(t) = B(s) + 1`, with `B` being `D` or `C`, are quantifier-free. -/
axiom comparisons_quantifier_free {α : Type} (N : ℕ) (B : ℕ → Name α)
    (hB : B = Name.D ∨ B = Name.C) (ℓ : ℕ) (hℓ : ℓ < 2 ^ N) (s t : Term Empty) :
    (valEq N B ℓ s).QuantifierFree ∧
    (valGe N (Name.C : ℕ → Name α) ℓ s).QuantifierFree ∧
    (valSame N B s t).QuantifierFree ∧
    (valSucc N B s t).QuantifierFree

/-- The formulas for the comparisons have size polynomial in `N`. -/
axiom comparisons_size :
    ∃ c d : ℕ, ∀ {α : Type} (N : ℕ) (B : ℕ → Name α), B = Name.D ∨ B = Name.C →
      ∀ ℓ < 2 ^ N, ∀ s t : Term Empty,
        (valEq N B ℓ s).size ≤ c * (N + 1) ^ d ∧
        (valGe N (Name.C : ℕ → Name α) ℓ s).size ≤ c * (N + 1) ^ d ∧
        (valSame N B s t).size ≤ c * (N + 1) ^ d ∧
        (valSucc N B s t).size ≤ c * (N + 1) ^ d

/-- The formulas express the comparisons: if `v` and `w` are the numbers
encoded at the values of `s` and `t`, then `B(s) = ℓ` holds if and only if
`v = ℓ`, `C(s) ≥ ℓ` if and only if `v ≥ ℓ`, `B(s) = B(t)` if and only if
`v = w`, and `B(t) = B(s) + 1` if and only if `w = v + 1`. -/
axiom comparisons_express {α A : Type} (N : ℕ) (B : ℕ → Name α)
    (hB : B = Name.D ∨ B = Name.C) (𝔅 : Struct (Name α) Empty A) (g : Var → A)
    (s t : Term Empty) (v w : ℕ)
    (hv : Encoded N B 𝔅 (𝔅.val g s) v) (hw : Encoded N B 𝔅 (𝔅.val g t) w) :
    (∀ ℓ < 2 ^ N, 𝔅.Sat g (valEq N B ℓ s) ↔ v = ℓ) ∧
    (B = Name.C → ∀ ℓ < 2 ^ N, 𝔅.Sat g (valGe N B ℓ s) ↔ ℓ ≤ v) ∧
    (𝔅.Sat g (valSame N B s t) ↔ v = w) ∧
    (𝔅.Sat g (valSucc N B s t) ↔ w = v + 1)

end Lax238815.PolynomialSize
