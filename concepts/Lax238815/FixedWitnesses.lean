import Lax238815.Types
import Lax238815.ScottNormalForm

/-!
---
title: Models with fixed witnesses, for one order and one foreign successor
type: definition
---
Let $\mathrm{O} = \{\preceq_1, \mathrm{S}_2\}$, and let $\varphi$ be a sentence
in Scott normal form, with universal conjunct $\chi$ and existential conjuncts
$\chi_1, \ldots, \chi_m$, where $m \leq |\varphi|$. In an ordered structure
$\mathfrak{A}$ we write $\preceq_2$ for the linear order on $A$ that induces
$\mathrm{S}_2$, unique as $A$ is finite. As $\preceq_2$ is not in the
signature, types do not mention it, and $\varphi$ constrains it only through
$\mathrm{S}_2$. Closeness is therefore $\mathrm{S}_2$-closeness: distinct
elements $a, b$ are close exactly when one sits directly above the other. In
every model of $\varphi$ we fix, for each element $a$ and each $i \leq m$, one
witness of $a$ for $\chi_i$, and regard this choice as part of the model. From
now on, by *witnesses* we mean only these, and whenever we change a model, we
also say how we choose them anew. A witness of $a$, which differs from $a$ by
the normal form, is called *close* if it is close to $a$, and *remote*
otherwise. Let $\mathrm{N}_1 = |\boldsymbol{\alpha}_{\varphi}|$ and
$\mathrm{N}_2 = |\boldsymbol{\beta}_{\varphi}|$, both exponential in
$|\varphi|$.

A model here is an ordered structure satisfying the sentence built from $\chi$
and $\chi_1, \ldots, \chi_m$, together with a linear order $\preceq_2$ that
induces $\mathrm{S}_2$ and with the fixed witnesses, all as data. That the
domain is finite and non-empty, and that the sentence is in Scott normal form,
are hypotheses of the statements that use such a model. Also defined here are
the *bottommost* and the *topmost* element, the least and the greatest element
of $\preceq_2$: they are words of the plane from Section 2, which need
$\preceq_2$. For this $\mathrm{O}$, closeness as defined for ordered structures
is $\mathrm{S}_2$-closeness. That $\mathrm{N}_1$ and $\mathrm{N}_2$ are
exponential in $|\varphi|$ is the observation on the number of types; the bound
$m \leq |\varphi|$, the uniqueness of $\preceq_2$, the remark on how $\varphi$
constrains $\preceq_2$ and the one on when two elements are close have no
statement here, and of the two kinds of witnesses only the remote ones are
defined. A successor relation $\mathrm{S}_i \in \mathrm{O}$ is called *foreign*,
as in the title, if the order $\preceq_i$ that induces it is not in $\mathrm{O}$.
-/

namespace Lax238815.FixedWitnesses

open Lax238815.Syntax Lax238815.Semantics Lax238815.OrderedStructures
open Lax238815.Types Lax238815.ScottNormalForm

variable {ν κ : Type}

/-- The distinguished symbols of Section 3: `⪯₁` and `S₂`. -/
def O : Set OrdSym := {OrdSym.le 1, OrdSym.succ 2}

/-- A model of the sentence `∀x∀y χ ∧ ⋀ᵢ ∀x∃y (x ≠ y ∧ χᵢ)` built from `χ`
and `χ₁, …, χₘ`: an ordered structure satisfying it, with a linear order `⪯₂`
that induces `S₂`, and with one fixed witness of every element for every
`χᵢ`. -/
structure Model {m : ℕ} (χ : Formula ν κ) (χs : Fin m → Formula ν κ) (A : Type) where
  /-- The underlying structure. -/
  str : Struct ν κ A
  /-- The structure is ordered. -/
  ordered : Ordered O str
  /-- The structure satisfies the sentence. -/
  models : str.Models (scott χ χs)
  /-- The linear order `⪯₂` that induces `S₂`. -/
  le₂ : A → A → Prop
  /-- `⪯₂` is a linear order. -/
  le₂_linear : IsLinOrd le₂
  /-- `S₂` is the successor relation of `⪯₂`. -/
  le₂_succ : str.ord (.succ 2) = succOf le₂
  /-- The fixed witness of `a` for `χᵢ`. -/
  wit : A → Fin m → A
  /-- A witness of `a` differs from `a`. -/
  wit_ne : ∀ a i, wit a i ≠ a
  /-- The witness of `a` for `χᵢ` satisfies `χᵢ` together with `a`. -/
  wit_sat : ∀ a i, str.Sat (asg a (wit a i)) (χs i)

namespace Model

variable {m : ℕ} {χ : Formula ν κ} {χs : Fin m → Formula ν κ} {A : Type}

/-- The bottommost element: the least element of `⪯₂`. -/
def Bottommost (𝔄 : Model χ χs A) (b : A) : Prop := ∀ a, 𝔄.le₂ b a

/-- The topmost element: the greatest element of `⪯₂`. -/
def Topmost (𝔄 : Model χ χs A) (b : A) : Prop := ∀ a, 𝔄.le₂ a b

/-- The witness of `a` for `χᵢ` is remote: it is not close to `a`. -/
def RemoteWitness (𝔄 : Model χ χs A) (a : A) (i : Fin m) : Prop :=
  Remote O 𝔄.str a (𝔄.wit a i)

end Model

/-- `N₁`: the number of `1`-types over the signature of `φ`. -/
noncomputable def N₁ (φ : Formula ν κ) : ℕ := (oneTypes O φ).ncard

/-- `N₂`: the number of `2`-types over the signature of `φ`. -/
noncomputable def N₂ (φ : Formula ν κ) : ℕ := (twoTypes O φ).ncard

end Lax238815.FixedWitnesses
