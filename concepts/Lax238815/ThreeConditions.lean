import Lax238815.ScottNormalForm

/-!
---
title: The three conditions for a model of a sentence in Scott normal form
type: observation
---
From now on, all models are ordered. Let $\psi$ be a sentence in Scott normal
form, with universal conjunct $\chi$ and existential conjuncts
$\chi_1, \ldots, \chi_m$. Then $\mathfrak{A} \models \psi$ amounts to three
conditions: (i) $\mathfrak{A}$ is ordered; (ii) every $1$-type realised in
$\mathfrak{A}$ entails $\chi(x, x)$ and every realised $2$-type entails $\chi$;
and (iii) every $a \in A$ admits *witnesses*
$w_1, \ldots, w_m \in A \setminus \{a\}$ with
$\mathfrak{A} \models \chi_i[a, w_i]$.

The structure $\mathfrak{A}$ is finite and non-empty. That $\mathfrak{A}$ is a
model of $\psi$ says that it is ordered and satisfies $\psi$. That a type
entails a quantifier-free formula is stated as the truth of the formula at the
elements realising the type: at $a, a$ for the $1$-type of $a$ and
$\chi(x, x)$, and at $a, b$ for the $2$-type of distinct $a, b$ and $\chi$.
-/

namespace Lax238815.ThreeConditions

open Lax238815.Syntax Lax238815.Semantics Lax238815.OrderedStructures
open Lax238815.ScottNormalForm

variable {ν κ A : Type}

/-- Condition (ii): every realised `1`-type entails `χ(x, x)`, and every
realised `2`-type entails `χ`. -/
def TypesEntail (𝔄 : Struct ν κ A) (χ : Formula ν κ) : Prop :=
  (∀ a, 𝔄.Sat (asg a a) χ) ∧ ∀ a b, a ≠ b → 𝔄.Sat (asg a b) χ

/-- `w₁, …, wₘ` are witnesses of `a`: they differ from `a`, and
`𝔄 ⊨ χᵢ[a, wᵢ]` for every `i`. -/
def Witnesses {m : ℕ} (𝔄 : Struct ν κ A) (χs : Fin m → Formula ν κ) (a : A)
    (w : Fin m → A) : Prop :=
  ∀ i, w i ≠ a ∧ 𝔄.Sat (asg a (w i)) (χs i)

/-- `𝔄` is a model of the sentence in Scott normal form with conjuncts `χ` and
`χ₁, …, χₘ` if and only if (i) `𝔄` is ordered, (ii) every realised type
entails the universal conjunct, and (iii) every element admits witnesses. -/
axiom three_conditions [Finite A] [Nonempty A] (O : Set OrdSym) {m : ℕ}
    (χ : Formula ν κ) (χs : Fin m → Formula ν κ) (hnf : IsNormalForm O χ χs)
    (𝔄 : Struct ν κ A) :
    (Ordered O 𝔄 ∧ 𝔄.Models (scott χ χs)) ↔
      Ordered O 𝔄 ∧ TypesEntail 𝔄 χ ∧ ∀ a, ∃ w : Fin m → A, Witnesses 𝔄 χs a w

end Lax238815.ThreeConditions
