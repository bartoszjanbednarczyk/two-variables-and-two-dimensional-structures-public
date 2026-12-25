import Lax238815.FixedWitnesses

/-!
---
title: Confining the remote witnesses
type: lemma
---
Let $\mathrm{O} = \{\preceq_1, \mathrm{S}_2\}$, let $\varphi$ be a sentence in
Scott normal form, and let $\mathfrak{A} \models \varphi$. There are a model
$\mathfrak{B} \models \varphi$ and a set $\mathrm{W} \subseteq B$ of size
$O(|\varphi|^3 \cdot \mathrm{N}_1)$ that contains the bottommost and the
topmost element of $B$, and every remote witness in $\mathfrak{B}$. Moreover,
$B = A$, and $\mathfrak{A}$ and $\mathfrak{B}$ agree on all $1$-types and on
$\preceq_1$, $\preceq_2$ and $\mathrm{S}_2$.

The constant of $O(\cdot)$ is chosen before the sentence and its signature. Both
models come with their order $\preceq_2$ and their fixed witnesses.
-/

namespace Lax238815.Confine

open Lax238815.Syntax Lax238815.Semantics Lax238815.OrderedStructures
open Lax238815.Types Lax238815.ScottNormalForm Lax238815.FixedWitnesses

/-- Lemma 3.3. -/
axiom confine : ∃ c : ℕ, ∀ {ν κ : Type} {m : ℕ} (χ : Formula ν κ) (χs : Fin m → Formula ν κ),
    IsNormalForm O χ χs →
    ∀ (A : Type) [Finite A] [Nonempty A] (𝔄 : Model χ χs A),
    ∃ (𝔅 : Model χ χs A) (W : Set A),
      W.ncard ≤ c * (scott χ χs).size ^ 3 * N₁ (scott χ χs) ∧
      (∀ b, 𝔅.Bottommost b → b ∈ W) ∧ (∀ b, 𝔅.Topmost b → b ∈ W) ∧
      (∀ a i, 𝔅.RemoteWitness a i → 𝔅.wit a i ∈ W) ∧
      (∀ a, tp1 O (scott χ χs) 𝔄.str a = tp1 O (scott χ χs) 𝔅.str a) ∧
      𝔄.str.ord (.le 1) = 𝔅.str.ord (.le 1) ∧ 𝔄.le₂ = 𝔅.le₂ ∧
      𝔄.str.ord (.succ 2) = 𝔅.str.ord (.succ 2)

end Lax238815.Confine
