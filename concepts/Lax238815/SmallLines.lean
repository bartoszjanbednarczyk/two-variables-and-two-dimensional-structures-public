import Lax238815.LinesOfModel
import Lax238815.LineBound

/-!
---
title: Shrinking all lines of a model
type: lemma
---
In the setting of Section 6, where $\varphi$ is an
$\mathrm{FO}^2[\{\preceq_1, \preceq_2, \mathrm{S}_2\}]$-sentence in Scott
normal form: let $\mathfrak{A} \models \varphi$. Then there is a
structure $\mathfrak{A}^{*} \models \varphi$ over the same domain, with the
same orders and $1$-types, together with witnessing sets for it, such that,
for each $a \in A$, the line $\mathrm{pl}^{\mathfrak{A}^{*}}(a)$ has at most
$\mathrm{L}$ elements.

The given $\mathfrak{A}$ is a plain finite non-empty ordered model, without
witnessing sets; $\mathfrak{A}^{*}$ comes as a model with fixed witnessing
sets, as in the definition of the lines of a model. The same orders means the
same $\preceq_1$ and $\preceq_2$. The $1$-types are over the signature of
$\varphi$, and the number of elements of a line is that of its domain.
-/

namespace Lax238815.SmallLines

open Lax238815.Syntax Lax238815.Semantics Lax238815.OrderedStructures
open Lax238815.Types Lax238815.ScottNormalForm Lax238815.ProcessingLine
open Lax238815.LinesOfModel Lax238815.LineBound

/-- Lemma 6.3. -/
axiom small_lines {ν κ : Type} {m : ℕ} (χ : Formula ν κ) (χs : Fin m → Formula ν κ)
    (hφ : IsNormalForm O χ χs)
    (A : Type) [Finite A] [Nonempty A] (𝔄 : Struct ν κ A) :
    Ordered O 𝔄 → 𝔄.Models (scott χ χs) →
    ∃ 𝔄' : Model χ χs A,
      𝔄'.str.ord (.le 1) = 𝔄.ord (.le 1) ∧ 𝔄'.str.ord (.le 2) = 𝔄.ord (.le 2) ∧
      (∀ a, tp1 O (scott χ χs) 𝔄'.str a = tp1 O (scott χ χs) 𝔄 a) ∧
      ∀ a, (𝔄'.lineOf a).dom.ncard ≤ boundL χ χs

end Lax238815.SmallLines
