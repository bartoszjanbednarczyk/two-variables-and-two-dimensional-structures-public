import Lax238815.LinesOfModel
import Lax238815.GluingRules

/-!
---
title: The lines of a model satisfy the gluing rules
type: lemma
---
Let $\varphi$ be an $\mathrm{FO}^2[\{\preceq_1, \preceq_2, \mathrm{S}_2\}]$-sentence
in Scott normal form, and fix a finite $\mathfrak{A} \models \varphi$ and its
witnessing sets. Let $a_1 \prec_2 \cdots \prec_2 a_k$ be an enumeration of $A$,
and set $\lambda_i = \mathrm{pl}^{\mathfrak{A}}(a_i)$ for all $i$. Then
$\lambda_1, \ldots, \lambda_k$ satisfy the gluing rules.

The gluing rules are meant with all their parts: the sequence is non-empty,
every $\lambda_i$ is a processing line, $\lambda_1$ is initial, $\lambda_k$
is final, and (G1)–(G4) hold for all $i < k$.
-/

namespace Lax238815.ModelGluing

open Lax238815.Syntax Lax238815.OrderedStructures Lax238815.ScottNormalForm
open Lax238815.ProcessingLine Lax238815.LinesOfModel Lax238815.GluingRules

/-- Lemma 6.6. -/
axiom model_gluing {ν κ : Type} {m : ℕ} (χ : Formula ν κ) (χs : Fin m → Formula ν κ)
    (hφ : IsNormalForm O χ χs)
    (A : Type) [Finite A] [Nonempty A] (𝔄 : Model χ χs A) (as : List A)
    (hsorted : as.Pairwise (strict (𝔄.str.ord (.le 2)))) (hall : ∀ a : A, a ∈ as) :
    Satisfied χ χs (as.map 𝔄.lineOf)

end Lax238815.ModelGluing
