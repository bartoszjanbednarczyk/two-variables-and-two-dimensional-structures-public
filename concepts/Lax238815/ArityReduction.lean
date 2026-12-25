import Lax238815.OrderedStructures

/-!
---
title: Eliminating predicates of arity zero or at least three
type: definition
---
Step 2 of the reduction to Scott normal form. From now on we require that
distinct constants denote distinct elements, and identify constants with the
elements they denote. Let $\varphi$ be the current sentence, $\mathrm{C}$ the
set of its constants, and $\Gamma$ the set of its
atoms whose predicate has arity at least $3$ or $0$. A *substitution* is a map
$\rho \colon \{x, y\} \to \mathrm{C} \cup \{x, y\}$; it acts letter by letter
on words over $\mathrm{C} \cup \{x, y\}$, leaving constants alone, and thus on
atoms. Let $\Gamma^{+} = \{\rho(\gamma) \mid \gamma \in \Gamma, \rho \text{ a
substitution}\}$. This set is closed under substitutions, and
$|\Gamma^{+}| \leq |\varphi| \cdot (|\mathrm{C}| + 2)^2$. For every
$\gamma \in \Gamma^{+}$ we take a fresh binary
predicate $\mathrm{P}_{\gamma}$, where $\mathrm{P}_{\gamma}(x, y)$ is to say
that $\gamma$ holds. Let $\hat{\varphi}$ be $\varphi$ with every
$\gamma \in \Gamma$ replaced by $\mathrm{P}_{\gamma}(x, y)$. The output is the
conjunction of $\forall x \forall y\, \hat{\varphi}$ and of the sentences
$$\forall x \forall y\, \big( \mathrm{P}_{\rho(\gamma)}(x, y) \leftrightarrow
\mathrm{P}_{\gamma}(\rho(x), \rho(y)) \big) \qquad (\heartsuit)$$
for all $\gamma \in \Gamma^{+}$ and all substitutions $\rho$.

The fresh predicate $\mathrm{P}_{\gamma}$ has the atom $\gamma$ as its name;
the old names are kept. The sentence $\varphi$ may use counting quantifiers. The
output is not built as one sentence, but given by its conjuncts and its models.
An ordered model of the output is an ordered structure that satisfies all its
conjuncts and in which distinct constants of $\varphi$ denote distinct elements,
as the reduction requires from its first step on. Also defined here is the tuple
$w[\bar{b}]$, which the paper introduces in the text that follows this passage:
for a word $w$ over $\mathrm{C} \cup \{x, y\}$ and a pair $\bar{b} \in B^2$, it
is obtained from $w$ by replacing $x$ by the first element of $\bar{b}$ and $y$
by the second one; a constant in $w$ is read as the element that it denotes. The
bound on $|\Gamma^{+}|$ includes that $\Gamma^{+}$ is finite.
-/

namespace Lax238815.ArityReduction

open Lax238815.Syntax Lax238815.Semantics Lax238815.OrderedStructures

variable {ν κ : Type}

/-- `Γ`: the atoms of `φ` whose predicate has arity `0` or at least `3`. -/
def Gamma (φ : Formula ν κ) : Set (Atom ν κ) :=
  {γ | γ ∈ φ.atoms ∧ ∃ R ts, γ = Atom.rel R ts ∧ (ts.length = 0 ∨ 3 ≤ ts.length)}

/-- A substitution: a map from `{x, y}` to the constants of `φ` and the
variables. -/
def IsSubst (φ : Formula ν κ) (ρ : Var → Term κ) : Prop :=
  ∀ v, (∃ v', ρ v = Term.var v') ∨ (∃ c ∈ φ.consts, ρ v = Term.const c)

/-- A substitution applied to a term: constants are left alone. -/
def substTerm (ρ : Var → Term κ) : Term κ → Term κ
  | .var v => ρ v
  | .const c => .const c

/-- A substitution applied to an atom. -/
def substAtom (ρ : Var → Term κ) : Atom ν κ → Atom ν κ
  | .eq s t => .eq (substTerm ρ s) (substTerm ρ t)
  | .ord o s t => .ord o (substTerm ρ s) (substTerm ρ t)
  | .rel R ts => .rel R (ts.map (substTerm ρ))

/-- `Γ⁺`: the atoms `ρ(γ)` for `γ ∈ Γ` and substitutions `ρ`. -/
def GammaPlus (φ : Formula ν κ) : Set (Atom ν κ) :=
  {γ' | ∃ γ ∈ Gamma φ, ∃ ρ, IsSubst φ ρ ∧ γ' = substAtom ρ γ}

/-- `Γ⁺` is closed under substitutions. -/
axiom gammaPlus_closed (φ : Formula ν κ) (γ : Atom ν κ) (hγ : γ ∈ GammaPlus φ)
    (ρ : Var → Term κ) (hρ : IsSubst φ ρ) : substAtom ρ γ ∈ GammaPlus φ

/-- `|Γ⁺| ≤ |φ| · (|C| + 2)²`. -/
axiom gammaPlus_card (φ : Formula ν κ) :
    (GammaPlus φ).Finite ∧ (GammaPlus φ).ncard ≤ φ.size * (φ.consts.ncard + 2) ^ 2

/-- The atom `P_γ(s, t)` of the fresh binary predicate `P_γ`. -/
def fresh (γ : Atom ν κ) (s t : Term κ) : Formula (ν ⊕ Atom ν κ) κ :=
  Formula.rel (Sum.inr γ) [s, t]

/-- An atom of `φ` in the output: `P_γ(x, y)` if `γ ∈ Γ`, and the atom itself
otherwise. -/
def hatAtom : Atom ν κ → Formula (ν ⊕ Atom ν κ) κ
  | .eq s t => .atom (.eq s t)
  | .ord o s t => .atom (.ord o s t)
  | .rel R ts =>
      if ts.length = 0 ∨ 3 ≤ ts.length then fresh (.rel R ts) Term.x Term.y
      else Formula.rel (Sum.inl R) ts

/-- `φ̂`: the formula `φ` with every `γ ∈ Γ` replaced by `P_γ(x, y)`. -/
def hat : Formula ν κ → Formula (ν ⊕ Atom ν κ) κ
  | .verum => .verum
  | .atom a => hatAtom a
  | .neg φ => .neg (hat φ)
  | .and φ ψ => .and (hat φ) (hat ψ)
  | .or φ ψ => .or (hat φ) (hat ψ)
  | .ex v φ => .ex v (hat φ)
  | .all v φ => .all v (hat φ)
  | .exGe n v φ => .exGe n v (hat φ)

/-- The sentence `(♥)` for `γ` and `ρ`:
`∀x∀y (P_{ρ(γ)}(x, y) ↔ P_γ(ρ(x), ρ(y)))`. -/
def heart (γ : Atom ν κ) (ρ : Var → Term κ) : Formula (ν ⊕ Atom ν κ) κ :=
  .all .x (.all .y (Formula.iff (fresh (substAtom ρ γ) Term.x Term.y) (fresh γ (ρ .x) (ρ .y))))

/-- `𝔅` is an ordered model of the output of Step 2 for `φ`, in which distinct
constants of `φ` denote distinct elements. -/
structure IsOutputModel {B : Type} (O : Set OrdSym) (φ : Formula ν κ)
    (𝔅 : Struct (ν ⊕ Atom ν κ) κ B) : Prop where
  /-- The structure is ordered. -/
  ordered : Ordered O 𝔅
  /-- Distinct constants denote distinct elements. -/
  distinct : ∀ c ∈ φ.consts, ∀ d ∈ φ.consts, 𝔅.const c = 𝔅.const d → c = d
  /-- The structure satisfies `∀x∀y φ̂`. -/
  hat : 𝔅.Models (.all .x (.all .y (hat φ)))
  /-- The structure satisfies every sentence `(♥)`. -/
  heart : ∀ γ ∈ GammaPlus φ, ∀ ρ, IsSubst φ ρ → 𝔅.Models (heart γ ρ)

/-- `w[b̄]`: the tuple obtained from the word `w` by replacing `x` by `b₁`,
`y` by `b₂`, and every constant by the element that it denotes. -/
def tuple {μ B : Type} (𝔅 : Struct μ κ B) (w : List (Term κ)) (b₁ b₂ : B) : List B :=
  w.map (𝔅.val (asg b₁ b₂))

end Lax238815.ArityReduction
