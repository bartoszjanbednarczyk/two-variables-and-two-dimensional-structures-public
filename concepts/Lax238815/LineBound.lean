import Lax238815.ProcessingLine

/-!
---
title: The bound on the size of lines
type: definition
---
For an $\mathrm{FO}^2[\{\preceq_1, \preceq_2, \mathrm{S}_2\}]$-sentence
$\varphi$ in Scott normal form with $m$ existential conjuncts, put
$\mathrm{M} = 2m(m+1)|\boldsymbol{\alpha}_{\varphi}| + 1$ and
$\mathrm{L} = 3 + m + 4(m+1)|\boldsymbol{\alpha}_{\varphi}| +
2(m+1)|\boldsymbol{\alpha}_{\varphi}|\mathrm{M}$. Both are in
$2^{O(|\varphi|)}$.

The constant of $O(\cdot)$ is chosen before the sentence and its signature.
-/

namespace Lax238815.LineBound

open Lax238815.Syntax Lax238815.Types Lax238815.ScottNormalForm
open Lax238815.ProcessingLine

variable {ν κ : Type}

/-- `M = 2m(m+1)|α_φ| + 1`, for the sentence with conjuncts `χ` and
`χ₁, …, χₘ`. -/
noncomputable def boundM {m : ℕ} (χ : Formula ν κ) (χs : Fin m → Formula ν κ) : ℕ :=
  2 * m * (m + 1) * (oneTypes O (scott χ χs)).ncard + 1

/-- `L = 3 + m + 4(m+1)|α_φ| + 2(m+1)|α_φ|M`. -/
noncomputable def boundL {m : ℕ} (χ : Formula ν κ) (χs : Fin m → Formula ν κ) : ℕ :=
  3 + m + 4 * (m + 1) * (oneTypes O (scott χ χs)).ncard +
    2 * (m + 1) * (oneTypes O (scott χ χs)).ncard * boundM χ χs

/-- `M` and `L` are in `2^{O(|φ|)}`. -/
axiom bound_exponential : ∃ c : ℕ, ∀ {ν κ : Type} {m : ℕ} (χ : Formula ν κ)
    (χs : Fin m → Formula ν κ), IsNormalForm O χ χs →
      boundM χ χs ≤ 2 ^ (c * (scott χ χs).size) ∧
      boundL χ χs ≤ 2 ^ (c * (scott χ χs).size)

end Lax238815.LineBound
