import Lax238815.ProcessingLine

/-!
---
title: The gluing rules
type: definition
---
For a sequence $\lambda_1, \ldots, \lambda_k$ of processing lines, we attach
the index $i$ to the data of $\lambda_i$, writing $P_i$, $a_i$,
$B_i^{\delta,\eta}(\alpha)$, and so on, and take $\min$ and $\max$ in the line
indexed by the $B$-set in their argument. A line is *initial* if
$P^{\downarrow} = \{a\}$, and *final* if $P^{\uparrow} = \emptyset$.

A sequence $\lambda_1, \ldots, \lambda_k$ of processing lines satisfies the
*gluing rules* if $\lambda_1$ is initial, $\lambda_k$ is final, and the
following hold for all $i < k$:

- **(G1) Line succession.** $a_i, a_{i+1} \in P_i \cap P_{i+1}$, and
  $\mathrm{S}_2(a_i, a_{i+1})$ holds in both $\lambda_i$ and $\lambda_{i+1}$.
- **(G2) Agreement and witness continuity.** Both $\lambda_i$ and
  $\lambda_{i+1}$ induce the same substructure on $P_i \cap P_{i+1}$, and
  $\mathrm{wst}^{\lambda_i}(b) \cap P_{i+1} =
  \mathrm{wst}^{\lambda_{i+1}}(b) \cap P_i$ for all $b \in P_i \cap P_{i+1}$.
- **(G3) Persistence of elements.**
  $P_i^{\uparrow} \setminus \{a_{i+1}\} \subseteq P_{i+1}^{\uparrow}$ and
  $P_{i+1}^{\downarrow} \setminus \{a_{i+1}\} \subseteq P_i^{\downarrow}$.
- **(G4) Extremal element update.** For
  $\alpha \in \boldsymbol{\alpha}_{\varphi}$, let $T_{i,\alpha} = \{a_{i+1}\}$
  if $\mathrm{tp}^{\lambda_i}(a_{i+1}) = \alpha$, and
  $T_{i,\alpha} = \emptyset$ otherwise. Then, for both
  $\eta \in \{\min, \max\}$, when read as an operator,
  $B_{i+1}^{\downarrow,\eta}(\alpha) = \eta\bigl(B_i^{\downarrow,\eta}(\alpha)
  \cup T_{i,\alpha}\bigr)$ and
  $B_i^{\uparrow,\eta}(\alpha) = \eta\bigl(B_{i+1}^{\uparrow,\eta}(\alpha) \cup
  T_{i,\alpha}\bigr)$.

Satisfying the gluing rules includes that the sequence has at least one line
and that each of its members is a processing line. The same substructure is
induced when the two lines agree on all predicates of $\varphi$ and on the
three distinguished symbols, for all tuples of common elements. As for
processing lines, that $\varphi$ is in Scott normal form, and so has no
constants, is a hypothesis of the results that use the rules.
-/

namespace Lax238815.GluingRules

open Lax238815.Syntax Lax238815.Semantics Lax238815.OrderedStructures
open Lax238815.Types Lax238815.ScottNormalForm Lax238815.ProcessingLine

variable {ν κ U : Type}

/-- The structures `𝔄` and `𝔅` induce the same substructure on `X`, over the
signature of `φ`. -/
def SameOn (φ : Formula ν κ) (X : Set U) (𝔄 𝔅 : Struct ν κ U) : Prop :=
  (∀ p ∈ φ.preds, ∀ ts : List U, ts.length = p.2 → (∀ t ∈ ts, t ∈ X) →
    (𝔄.rel p.1 ts ↔ 𝔅.rel p.1 ts)) ∧
  (∀ o ∈ O, ∀ b ∈ X, ∀ c ∈ X, 𝔄.ord o b c ↔ 𝔅.ord o b c)

/-- `T_{i,α}`, for consecutive lines `ℓ = λᵢ` and `ℓ' = λᵢ₊₁`: the set
`{aᵢ₊₁}` if the `1`-type of `aᵢ₊₁` in `λᵢ` is `α`, and the empty set
otherwise. -/
def crossing (φ : Formula ν κ) (ℓ ℓ' : Line ν κ U) (α : Set (Atom ν κ)) : Set U :=
  {b | b = ℓ'.a ∧ tp1 O φ ℓ.str ℓ'.a = α}

/-- The rules (G1)–(G4) for two consecutive lines `ℓ = λᵢ` and
`ℓ' = λᵢ₊₁`. -/
structure Glue {m : ℕ} (χ : Formula ν κ) (χs : Fin m → Formula ν κ) (ℓ ℓ' : Line ν κ U) :
    Prop where
  /-- (G1): `aᵢ, aᵢ₊₁ ∈ Pᵢ ∩ Pᵢ₊₁`. -/
  G1_mem : ℓ.a ∈ ℓ.dom ∩ ℓ'.dom ∧ ℓ'.a ∈ ℓ.dom ∩ ℓ'.dom
  /-- (G1): `S₂(aᵢ, aᵢ₊₁)` holds in both lines. -/
  G1_succ : ℓ.str.ord (.succ 2) ℓ.a ℓ'.a ∧ ℓ'.str.ord (.succ 2) ℓ.a ℓ'.a
  /-- (G2): both lines induce the same substructure on `Pᵢ ∩ Pᵢ₊₁`. -/
  G2_same : SameOn (scott χ χs) (ℓ.dom ∩ ℓ'.dom) ℓ.str ℓ'.str
  /-- (G2): witness continuity. -/
  G2_wst : ∀ b ∈ ℓ.dom ∩ ℓ'.dom, ℓ.wst b ∩ ℓ'.dom = ℓ'.wst b ∩ ℓ.dom
  /-- (G3): `Pᵢ^↑ ∖ {aᵢ₊₁} ⊆ Pᵢ₊₁^↑`. -/
  G3_above : ℓ.above \ {ℓ'.a} ⊆ ℓ'.above
  /-- (G3): `Pᵢ₊₁^↓ ∖ {aᵢ₊₁} ⊆ Pᵢ^↓`. -/
  G3_below : ℓ'.below \ {ℓ'.a} ⊆ ℓ.below
  /-- (G4): `Bᵢ₊₁^{↓,η}(α) = η(Bᵢ^{↓,η}(α) ∪ T_{i,α})`, with `η` taken in
  `λᵢ`. -/
  G4_below : ∀ α ∈ oneTypes O (scott χ χs), ∀ η,
    ℓ'.ofType (scott χ χs) α (ℓ'.B .below η) =
      ℓ.extreme (m + 1) η
        (ℓ.ofType (scott χ χs) α (ℓ.B .below η) ∪ crossing (scott χ χs) ℓ ℓ' α)
  /-- (G4): `Bᵢ^{↑,η}(α) = η(Bᵢ₊₁^{↑,η}(α) ∪ T_{i,α})`, with `η` taken in
  `λᵢ₊₁`. -/
  G4_above : ∀ α ∈ oneTypes O (scott χ χs), ∀ η,
    ℓ.ofType (scott χ χs) α (ℓ.B .above η) =
      ℓ'.extreme (m + 1) η
        (ℓ'.ofType (scott χ χs) α (ℓ'.B .above η) ∪ crossing (scott χ χs) ℓ ℓ' α)

/-- The line is initial: `P^↓ = {a}`. -/
def Initial (ℓ : Line ν κ U) : Prop := ℓ.below = {ℓ.a}

/-- The line is final: `P^↑ = ∅`. -/
def Final (ℓ : Line ν κ U) : Prop := ℓ.above = ∅

/-- The sequence `ls` consists of processing lines and satisfies the gluing
rules: its first line is initial, its last line is final, and (G1)–(G4) hold
for every two consecutive lines. -/
structure Satisfied {m : ℕ} (χ : Formula ν κ) (χs : Fin m → Formula ν κ)
    (ls : List (Line ν κ U)) : Prop where
  /-- The sequence has at least one line. -/
  nonempty : ls ≠ []
  /-- Every member of the sequence is a processing line. -/
  lines : ∀ ℓ ∈ ls, IsProcessingLine χ χs ℓ
  /-- The first line is initial. -/
  initial : ∀ ℓ, ls.head? = some ℓ → Initial ℓ
  /-- The last line is final. -/
  final : ∀ ℓ, ls.getLast? = some ℓ → Final ℓ
  /-- (G1)–(G4) hold for consecutive lines. -/
  glue : ∀ (i : ℕ) (ℓ ℓ' : Line ν κ U), ls[i]? = some ℓ → ls[i + 1]? = some ℓ' →
    Glue χ χs ℓ ℓ'

end Lax238815.GluingRules
