import Lax238815.TreeFormula
import Lax238815.TreeHom

/-!
---
title: Transitive models of the tree sentence contain an image of the configuration tree
type: lemma
---
In the setting of Appendix B, where $\mathfrak{A}$ is the
$\mathrm{N}$-configuration tree: we have
$\mathfrak{A} \models \varphi_{\mathrm{tree}}$. Moreover, for every
$\sigma_{\mathrm{enc}}$-structure $\mathfrak{B} \models \varphi_{\mathrm{tree}}$
interpreting $\downarrow^{+}$ as a transitive relation, there is a tree
homomorphism into $\mathfrak{B}$.

The structure $\mathfrak{B}$ is finite and non-empty. The lemma is stated for
every $\mathrm{N}$, and involves no machine.
-/

namespace Lax238815.Tree

open Lax238815.Semantics Lax238815.ConfigurationTree
open Lax238815.TreeFormula Lax238815.TreeHom

/-- Lemma B.4, first part: the configuration tree satisfies `φ_tree`. -/
axiom tree_models (N : ℕ) : (configTree N).Models (phiTree N)

/-- Lemma B.4, second part: a model of `φ_tree` in which `↓⁺` is transitive
admits a tree homomorphism. -/
axiom tree_hom (N : ℕ) {B : Type} [Finite B] [Nonempty B] (𝔅 : Struct (Name Empty) Empty B) :
    𝔅.Models (phiTree N) →
    (∀ a b c, 𝔅.rel .desc [a, b] → 𝔅.rel .desc [b, c] → 𝔅.rel .desc [a, c]) →
    ∃ h : Cell N → B, IsTreeHom N 𝔅 h

end Lax238815.Tree
