import Mathlib.Data.List.OfFn
import Lax238815.ThreeConditions
import Lax238815Proofs.FormulaFacts

set_option linter.unusedVariables.analyzeTactics true

/-!
# The three conditions for a model of a sentence in Scott normal form

A structure is an ordered model of the sentence `∀x∀y χ ∧ ⋀ᵢ ∀x∃y (x ≠ y ∧ χᵢ)` if and only
if it is ordered, the universal conjunct `χ` holds at every element and at every pair of
distinct elements, and every element has witnesses for the existential conjuncts. The paper
states this without proof, as a reading of the shape of the sentence ("thus amounts to").
The evident argument: the first conjunct quantifies over all pairs, which are the pairs
`a, a` and the pairs of distinct elements, and the `i`-th of the remaining conjuncts asks
for the `i`-th witness of every element.
-/

namespace Lax238815Proofs

open Lax238815.Syntax Lax238815.Semantics Lax238815.OrderedStructures
open Lax238815.ScottNormalForm Lax238815.ThreeConditions

variable {ν κ A : Type}

/-- Paper: "Writing $\psi$ as above, $\mathfrak{A} \models \psi$ thus amounts to three
conditions: (i) $\mathfrak{A}$ is ordered; (ii) every $1$-type realised in $\mathfrak{A}$
entails $\chi(x, x)$ and every realised $2$-type entails $\chi$; and (iii) every $a \in A$
admits witnesses $w_1, \ldots, w_m \in A \setminus \{a\}$ with
$\mathfrak{A} \models \chi_i[a, w_i]$."
Paper uses: none -/
theorem ThreeConditions.step1 (O : Set OrdSym) {m : ℕ} (χ : Formula ν κ)
    (χs : Fin m → Formula ν κ) (𝔄 : Struct ν κ A) :
    (Ordered O 𝔄 ∧ 𝔄.Models (scott χ χs)) ↔
      Ordered O 𝔄 ∧ TypesEntail 𝔄 χ ∧ ∀ a, ∃ w : Fin m → A, Witnesses 𝔄 χs a w := by
  refine and_congr_right fun _ => ?_
  constructor
  · intro hψ
    -- read off at the assignment `x, y ↦ a` of each element `a`, as `A` may be empty
    have h := fun a => (FormulaFacts.sat_scott_iff 𝔄 χ χs (asg a a)).1 (hψ (asg a a))
    exact ⟨⟨fun a => (h a).1.1 a, fun a b hab => (h a).1.2 a b hab⟩, fun a => (h a).2 a⟩
  · intro h g
    exact (FormulaFacts.sat_scott_iff 𝔄 χ χs g).2 h

/--
---
conclusion: Lax238815.ThreeConditions.three_conditions
---
The paper reads the three conditions off the shape of the sentence in Scott normal form and
gives no further argument; the equivalence is that single step.
-/
theorem ThreeConditions [Finite A] [Nonempty A] (O : Set OrdSym) {m : ℕ}
    (χ : Formula ν κ) (χs : Fin m → Formula ν κ) (_hnf : IsNormalForm O χ χs)
    (𝔄 : Struct ν κ A) :
    (Ordered O 𝔄 ∧ 𝔄.Models (scott χ χs)) ↔
      Ordered O 𝔄 ∧ TypesEntail 𝔄 χ ∧ ∀ a, ∃ w : Fin m → A, Witnesses 𝔄 χs a w := by
  -- paper: "From now on, all models are ordered. Writing ψ as above, 𝔄 ⊨ ψ thus amounts to
  -- three conditions: (i) 𝔄 is ordered; (ii) every 1-type realised in 𝔄 entails χ(x, x) and
  -- every realised 2-type entails χ; and (iii) every a ∈ A admits witnesses
  -- w₁, …, wₘ ∈ A ∖ {a} with 𝔄 ⊨ χᵢ[a, wᵢ]."
  have h := ThreeConditions.step1 O χ χs 𝔄
  exact h

end Lax238815Proofs
