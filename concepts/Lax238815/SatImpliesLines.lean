import Lax238815.GluingRules
import Lax238815.LineBound

/-!
---
title: A finite model yields a sequence of small processing lines
type: lemma
---
Let $\varphi$ be an $\mathrm{FO}^2[\{\preceq_1, \preceq_2, \mathrm{S}_2\}]$-sentence
in Scott normal form. If $\varphi$ has a finite model, then some sequence of
processing lines, each with at most $\mathrm{L}$ elements named in
$\{1, \ldots, 2\mathrm{L}\}$, satisfies the gluing rules.

A finite model is a finite non-empty structure that satisfies $\varphi$ and is
ordered with respect to $\{\preceq_1, \preceq_2, \mathrm{S}_2\}$. The number
$\mathrm{L}$ is the bound on the size of lines.
-/

namespace Lax238815.SatImpliesLines

open Lax238815.Syntax Lax238815.OrderedStructures Lax238815.ScottNormalForm
open Lax238815.ProcessingLine Lax238815.GluingRules Lax238815.LineBound

/-- Lemma 6.7. -/
axiom sat_implies_lines {ν κ : Type} {m : ℕ} (χ : Formula ν κ) (χs : Fin m → Formula ν κ)
    (hφ : IsNormalForm O χ χs) :
    FinSat O (scott χ χs) →
    ∃ ls : List (Line ν κ ℕ), Satisfied χ χs ls ∧
      ∀ ℓ ∈ ls, ℓ.dom.ncard ≤ boundL χ χs ∧
        ∀ n ∈ ℓ.dom, 1 ≤ n ∧ n ≤ 2 * boundL χ χs

end Lax238815.SatImpliesLines
