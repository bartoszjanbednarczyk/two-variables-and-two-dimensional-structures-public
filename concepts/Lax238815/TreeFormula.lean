import Lax238815.ConfigurationTree

/-!
---
title: The sentence for configuration trees
type: definition
---
Comparisons of the depths $\mathrm{D}(x)$ and positions $\mathrm{C}(x)$ encoded
at $x$, such as $\mathrm{D}(x) = \ell$ or $\mathrm{C}(y) = \mathrm{C}(x) + 1$,
are expressible by quantifier-free formulas of size polynomial in
$\mathrm{N}$; for example $\mathrm{D}(x) = \ell$ is the conjunction of
$\mathrm{D}_i(x)$ for the bits $1$ of $\ell$ and $\neg\mathrm{D}_i(x)$ for its
bits $0$. The sentence $\varphi_{\mathrm{tree}}$ is the conjunction of
$$\exists x\, \big( \mathrm{D}(x) = 0 \land \mathrm{C}(x) = 0 \land
\neg\mathrm{L}(x) \big),$$
$$\forall x\, \big( \mathrm{C}(x) \neq 2^{\mathrm{N}} - 1 \to \exists y\,
( x \downarrow^{+} y \land \mathrm{D}(y) = \mathrm{D}(x) \land
\mathrm{C}(y) = \mathrm{C}(x) + 1 \land (\mathrm{L}(x) \leftrightarrow
\mathrm{L}(y)) ) \big),$$
$$\forall x\, \big( (\mathrm{C}(x) = 2^{\mathrm{N}} - 1 \land
\mathrm{D}(x) \neq 2^{\mathrm{N}} - 1) \to \bigwedge_{b \in \{0, 1\}}
\exists y\, ( x \downarrow^{+} y \land \mathrm{D}(y) = \mathrm{D}(x) + 1 \land
\mathrm{C}(y) = 0 \land \mu_b(y) ) \big),$$
where $\mu_0 = \mathrm{L}$ and $\mu_1 = \neg\mathrm{L}$.

The formula for $\mathrm{C}(y) = \mathrm{C}(x) + 1$ is the one that the paper
gives in its appendix on runs: as bits are numbered most significant first, it
is
$$\bigvee_{i < \mathrm{N}} \big( \neg\mathrm{C}_i(x) \land \mathrm{C}_i(y) \land
\bigwedge_{j > i} (\mathrm{C}_j(x) \land \neg\mathrm{C}_j(y)) \land
\bigwedge_{j < i} (\mathrm{C}_j(x) \leftrightarrow \mathrm{C}_j(y)) \big).$$
The comparisons $\mathrm{D}(y) = \mathrm{D}(x) + 1$ and $\mathrm{C}(x) = \ell$
use the same two patterns on the other family of bits. The comparisons
$\mathrm{C}(x) \geq \ell$, $\mathrm{D}(x) = \mathrm{D}(y)$ and
$\mathrm{C}(x) = \mathrm{C}(y)$, for which the paper gives no formula, are
written out in the same way: bit by bit, most significant bit first. That all
these formulas are quantifier-free, have size polynomial in $\mathrm{N}$ and
express the comparisons is a statement of its own. The conjuncts of
$\varphi_{\mathrm{tree}}$ adapt axioms of Kieroński, *On the Complexity of the
Two-Variable Guarded Fragment with Transitive Guards* (2006). A model of
$\varphi_{\mathrm{tree}}$ need not be a configuration tree.
-/

namespace Lax238815.TreeFormula

open Lax238815.Syntax Lax238815.ConfigurationTree

/-- The formulas over the predicate names of `σ_enc`, for all `N`, and further
names; they have no constants. The type fixes no arities, and distinguished
symbols may occur: where the signature matters, it is a hypothesis. -/
abbrev Fm (α : Type) : Type := Formula (Name α) Empty

variable {α : Type}

/-- The atom `P(t)` for a unary predicate `P`. -/
def unary (P : Name α) (t : Term Empty) : Fm α := Formula.rel P [t]

/-- The atom `s ↓⁺ t`. -/
def desc (s t : Term Empty) : Fm α := Formula.rel .desc [s, t]

/-- The literal `Bᵢ(t)` if `b` is `1`, and `¬Bᵢ(t)` if `b` is `0`. -/
def bitLit (B : ℕ → Name α) (i : ℕ) (b : Bool) (t : Term Empty) : Fm α :=
  if b then unary (B i) t else .neg (unary (B i) t)

/-- `B(t) = ℓ`, for `ℓ < 2^N` and the number `B(t)` encoded at `t` by the bits
`B₀, …, B_{N-1}`: the conjunction of `Bᵢ(t)` for the bits `1` of `ℓ` and of
`¬Bᵢ(t)` for its bits `0`. -/
def valEq (N : ℕ) (B : ℕ → Name α) (ℓ : ℕ) (t : Term Empty) : Fm α :=
  Formula.bigAnd ((List.range N).map fun i => bitLit B i (msbBit N i ℓ) t)

/-- `B(t) ≥ ℓ`, for `ℓ < 2^N`: either `B(t) = ℓ`, or at the first bit where they
differ `B(t)` has `1` and `ℓ` has `0`. -/
def valGe (N : ℕ) (B : ℕ → Name α) (ℓ : ℕ) (t : Term Empty) : Fm α :=
  .or (valEq N B ℓ t)
    (Formula.bigOr (((List.range N).filter fun i => !msbBit N i ℓ).map fun i =>
      .and (unary (B i) t)
        (Formula.bigAnd ((List.range i).map fun j => bitLit B j (msbBit N j ℓ) t))))

/-- `B(s) = B(t)`. -/
def valSame (N : ℕ) (B : ℕ → Name α) (s t : Term Empty) : Fm α :=
  Formula.bigAnd ((List.range N).map fun i => Formula.iff (unary (B i) s) (unary (B i) t))

/-- `B(t) = B(s) + 1`. -/
def valSucc (N : ℕ) (B : ℕ → Name α) (s t : Term Empty) : Fm α :=
  Formula.bigOr ((List.range N).map fun i =>
    .and
      (.and
        (.and (.neg (unary (B i) s)) (unary (B i) t))
        (Formula.bigAnd (((List.range N).filter fun j => i < j).map fun j =>
          .and (unary (B j) s) (.neg (unary (B j) t)))))
      (Formula.bigAnd ((List.range i).map fun j =>
        Formula.iff (unary (B j) s) (unary (B j) t))))

/-- The first conjunct of `φ_tree`: the first cell of the root configuration
exists. -/
def phiRoot (N : ℕ) : Fm α :=
  .ex .x (.and (.and (valEq N .D 0 Term.x) (valEq N .C 0 Term.x)) (.neg (unary .L Term.x)))

/-- The second conjunct of `φ_tree`: every cell but the last of its
configuration has a next cell. -/
def phiNext (N : ℕ) : Fm α :=
  .all .x (Formula.imp (.neg (valEq N .C (2 ^ N - 1) Term.x))
    (.ex .y
      (.and
        (.and
          (.and (desc Term.x Term.y) (valSame N .D Term.y Term.x))
          (valSucc N .C Term.x Term.y))
        (Formula.iff (unary .L Term.x) (unary .L Term.y)))))

/-- `∃y (x ↓⁺ y ∧ D(y) = D(x) + 1 ∧ C(y) = 0 ∧ μ(y))`. -/
def phiChild (N : ℕ) (μ : Fm α) : Fm α :=
  .ex .y
    (.and
      (.and
        (.and (desc Term.x Term.y) (valSucc N .D Term.x Term.y))
        (valEq N .C 0 Term.y))
      μ)

/-- The third conjunct of `φ_tree`: below the last cell of every configuration
of depth less than `2^N - 1` lie the first cells of a left and of a right
child. -/
def phiChildren (N : ℕ) : Fm α :=
  .all .x (Formula.imp
    (.and (valEq N .C (2 ^ N - 1) Term.x) (.neg (valEq N .D (2 ^ N - 1) Term.x)))
    (.and (phiChild N (unary .L Term.y)) (phiChild N (.neg (unary .L Term.y)))))

/-- The sentence `φ_tree`. -/
def phiTree (N : ℕ) : Fm α :=
  .and (.and (phiRoot N) (phiNext N)) (phiChildren N)

end Lax238815.TreeFormula
