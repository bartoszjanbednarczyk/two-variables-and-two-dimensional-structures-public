import Lax238815.ConfigurationTree

/-!
---
title: Tree homomorphisms
type: definition
---
Let $\mathfrak{A}$ be the $\mathrm{N}$-configuration tree. A *tree
homomorphism* into a $\sigma_{\mathrm{enc}}$-structure $\mathfrak{B}$ is a map
$\mathfrak{h} \colon A \to B$ such that, for all $a, b \in A$ and every unary
$\mathrm{P} \in \sigma_{\mathrm{enc}}$, we have $a \in \mathrm{P}^{\mathfrak{A}}$
if and only if $\mathfrak{h}(a) \in \mathrm{P}^{\mathfrak{B}}$, and
$a \downarrow^{+} b$ implies $\mathfrak{h}(a) \downarrow^{+} \mathfrak{h}(b)$.

That $\mathfrak{B}$ is finite and non-empty is a hypothesis of the results that
use the definition.
-/

namespace Lax238815.TreeHom

open Lax238815.Semantics Lax238815.ConfigurationTree

/-- `h` is a tree homomorphism from the `N`-configuration tree into `𝔅`. -/
def IsTreeHom (N : ℕ) {B : Type} (𝔅 : Struct (Name Empty) Empty B) (h : Cell N → B) : Prop :=
  (∀ P : Name Empty, IsEncUnary N P →
    ∀ a, (configTree N).rel P [a] ↔ 𝔅.rel P [h a]) ∧
  (∀ a b, (configTree N).rel .desc [a, b] → 𝔅.rel .desc [h a, h b])

end Lax238815.TreeHom
