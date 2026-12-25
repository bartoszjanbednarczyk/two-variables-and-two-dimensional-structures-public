import Lax238815.FixedWitnesses

/-!
---
title: The exponential-model property for one order and one foreign successor
type: lemma
---
Let $\varphi$ be an $\mathrm{FO}^2[\{\preceq_1, \mathrm{S}_2\}]$-sentence in
Scott normal form. If $\varphi$ has a finite ordered model, then it has one of
size $2^{O(|\varphi|)}$.

The constant of $O(\cdot)$ is chosen before the sentence and its signature. The
models are plain finite ordered structures, without fixed witnesses.
-/

namespace Lax238815.ExpModel

open Lax238815.Syntax Lax238815.Semantics Lax238815.OrderedStructures
open Lax238815.ScottNormalForm Lax238815.FixedWitnesses

/-- Lemma 3.2. -/
axiom exp_model : ∃ c : ℕ, ∀ {ν κ : Type} (φ : Formula ν κ),
    InNormalForm O φ → FinSat O φ →
    ∃ (A : Type) (_ : Finite A) (_ : Nonempty A) (𝔄 : Struct ν κ A),
      Ordered O 𝔄 ∧ 𝔄.Models φ ∧ Nat.card A ≤ 2 ^ (c * φ.size)

end Lax238815.ExpModel
