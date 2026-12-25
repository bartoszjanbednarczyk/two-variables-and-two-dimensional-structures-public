import Lax238815.LinesOfModel

/-!
---
title: The line of an element is a processing line
type: lemma
---
Let $\varphi$ be an $\mathrm{FO}^2[\{\preceq_1, \preceq_2, \mathrm{S}_2\}]$-sentence
in Scott normal form, and fix a finite $\mathfrak{A} \models \varphi$ and its
witnessing sets. For every $a \in A$, the structure
$\mathrm{pl}^{\mathfrak{A}}(a)$ is a processing line.
-/

namespace Lax238815.ModelLine

open Lax238815.Syntax Lax238815.ScottNormalForm Lax238815.ProcessingLine
open Lax238815.LinesOfModel

/-- Lemma 6.5. -/
axiom model_line {ν κ : Type} {m : ℕ} (χ : Formula ν κ) (χs : Fin m → Formula ν κ)
    (hφ : IsNormalForm O χ χs)
    (A : Type) [Finite A] [Nonempty A] (𝔄 : Model χ χs A) (a : A) :
    IsProcessingLine χ χs (𝔄.lineOf a)

end Lax238815.ModelLine
