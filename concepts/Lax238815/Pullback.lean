import Lax238815.TreeFormula
import Lax238815.TreeHom
import Lax238815.UniversalSentences

/-!
---
title: Universal sentences pull back along tree homomorphisms
type: lemma
---
Let $\mathfrak{h}$ be a tree homomorphism into $\mathfrak{B}$, let
$\mathfrak{B}'$ be an expansion of $\mathfrak{B}$ by $\sigma_{\mathrm{aux}}$,
and let $\mathfrak{A}'$ be the expansion of $\mathfrak{A}$ by
$\sigma_{\mathrm{aux}}$ with
$\mathrm{P}^{\mathfrak{A}'} = \mathfrak{h}^{-1}(\mathrm{P}^{\mathfrak{B}'})$ for
every $\mathrm{P} \in \sigma_{\mathrm{aux}}$. Then $\mathfrak{A}'$ satisfies
all universal equality-free sentences that hold in $\mathfrak{B}'$ and use
$\downarrow^{+}$ only negatively.

Here $\mathfrak{A}$ is the $\mathrm{N}$-configuration tree and $\mathfrak{B}$
is a finite non-empty $\sigma_{\mathrm{enc}}$-structure. Further,
$\sigma_{\mathrm{aux}}$ is any set of unary predicates, and the sentences are
over $\sigma_{\mathrm{enc}} \cup \sigma_{\mathrm{aux}}$, so they have no
distinguished symbols.
-/

namespace Lax238815.Pullback

open Lax238815.Syntax Lax238815.Semantics Lax238815.ConfigurationTree
open Lax238815.TreeFormula Lax238815.TreeHom Lax238815.UniversalSentences

/-- Lemma B.3. -/
axiom pullback {α B : Type} [Finite B] [Nonempty B] (N : ℕ)
    (𝔅 : Struct (Name Empty) Empty B) (h : Cell N → B) (hh : IsTreeHom N 𝔅 h)
    (P : α → B → Prop) (θ : Fm α) (hθ : θ.IsSentence)
    (hsig : θ.preds ⊆ sigEnc N ∪ sigAux) (hord : θ.ordSyms = ∅)
    (hu : Universal θ) (he : EqualityFree θ) (hd : OnlyNegatively .desc θ) :
    (expandBy 𝔅 P).Models θ →
      (expandBy (configTree N) fun p c => P p (h c)).Models θ

end Lax238815.Pullback
