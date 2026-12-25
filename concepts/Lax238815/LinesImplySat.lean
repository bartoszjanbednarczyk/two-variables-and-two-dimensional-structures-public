import Lax238815.GluingRules

/-!
---
title: Gluing processing lines into a model
type: lemma
---
In the setting of Section 6, where $\varphi$ is an
$\mathrm{FO}^2[\{\preceq_1, \preceq_2, \mathrm{S}_2\}]$-sentence in Scott
normal form: if processing lines $\lambda_1, \ldots, \lambda_k$ satisfy the
gluing rules, then $\varphi$ has a finite model.

The lines may be over any universe of names. The gluing rules are meant with
all their parts: the sequence is non-empty, every $\lambda_i$ is a processing
line, $\lambda_1$ is initial, $\lambda_k$ is final, and (G1)–(G4) hold for all
$i < k$. A finite model is a finite non-empty structure that satisfies
$\varphi$ and is ordered with respect to
$\{\preceq_1, \preceq_2, \mathrm{S}_2\}$.
-/

namespace Lax238815.LinesImplySat

open Lax238815.Syntax Lax238815.OrderedStructures Lax238815.ScottNormalForm
open Lax238815.ProcessingLine Lax238815.GluingRules

/-- Lemma 6.8. -/
axiom lines_imply_sat {ν κ U : Type} {m : ℕ} (χ : Formula ν κ) (χs : Fin m → Formula ν κ)
    (hφ : IsNormalForm O χ χs) (ls : List (Line ν κ U)) :
    Satisfied χ χs ls → FinSat O (scott χ χs)

end Lax238815.LinesImplySat
