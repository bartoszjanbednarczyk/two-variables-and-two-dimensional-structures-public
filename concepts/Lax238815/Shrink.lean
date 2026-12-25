import Lax238815.FixedWitnesses

/-!
---
title: Shrinking a model between the confined witnesses
type: lemma
---
In the setting of Section 3, where $\mathrm{O} = \{\preceq_1, \mathrm{S}_2\}$
and $\varphi$ is a sentence in Scott normal form: let
$\mathfrak{A} \models \varphi$ and let
$\mathrm{W} \subseteq A$ contain the bottommost and the topmost element of $A$,
and every remote witness in $\mathfrak{A}$. Then $\varphi$ has a model of size
at most $|\mathrm{W}| \cdot (\mathrm{N}_2 + 1)^2$.

The given $\mathfrak{A}$ is a finite non-empty model with its order
$\preceq_2$ and its fixed witnesses, to which the bottommost and the topmost
element and the remote witnesses refer. The model asserted is a finite
non-empty ordered structure satisfying $\varphi$, without an order $\preceq_2$
or fixed witnesses as data; its size is the number of its elements.
-/

namespace Lax238815.Shrink

open Lax238815.Syntax Lax238815.Semantics Lax238815.OrderedStructures
open Lax238815.Types Lax238815.ScottNormalForm Lax238815.FixedWitnesses

/-- Lemma 3.4. -/
axiom shrink {ν κ : Type} {m : ℕ} (χ : Formula ν κ) (χs : Fin m → Formula ν κ)
    (hφ : IsNormalForm O χ χs)
    (A : Type) [Finite A] [Nonempty A] (𝔄 : Model χ χs A) (W : Set A)
    (hbot : ∀ b, 𝔄.Bottommost b → b ∈ W) (htop : ∀ b, 𝔄.Topmost b → b ∈ W)
    (hrem : ∀ a i, 𝔄.RemoteWitness a i → 𝔄.wit a i ∈ W) :
    ∃ (B : Type) (_ : Finite B) (_ : Nonempty B) (𝔅 : Struct ν κ B),
      Ordered O 𝔅 ∧ 𝔅.Models (scott χ χs) ∧
        Nat.card B ≤ W.ncard * (N₂ (scott χ χs) + 1) ^ 2

end Lax238815.Shrink
