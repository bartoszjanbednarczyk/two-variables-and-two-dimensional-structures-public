import Lax238815.ConstantElimination

/-!
---
title: Eliminating nested quantifiers
type: observation
---
Step 4 of the reduction to Scott normal form. We are left with a sentence
$\varphi$ without constants whose predicates have arity $1$ or $2$. Read
$\forall$ as $\neg\exists\neg$. As long as $\varphi$ contains a quantifier, we
choose a subformula $\theta = \exists v\, \eta$ with $\eta$ quantifier-free,
let $u$ be the variable other than $v$, replace $\theta$ by
$\mathrm{P}_{\theta}(u)$ for a fresh unary predicate $\mathrm{P}_{\theta}$, and
set aside $\forall u\, (\mathrm{P}_{\theta}(u) \leftrightarrow \theta)$, that
is,
$$\forall u \forall v\, \big( \eta \to \mathrm{P}_{\theta}(u) \big) \land
\forall u \exists v\, \big( \mathrm{P}_{\theta}(u) \to \eta \big).$$
This turns $\varphi$ into a quantifier-free formula $\varphi_0$. Every
structure expands in exactly one way to a model of the sentences set aside, and
there $\varphi_0$ is equivalent to $\varphi$, whatever the values of $x$ and
$y$. So the conjunction of $\forall x \forall y\, \varphi_0$ and of the
sentences set aside is a faithful output.

The fresh predicate $\mathrm{P}_{\theta}$ has the formula $\theta$ as its name,
so equal subformulas get the same predicate; the old names are kept. One
occurrence of $\theta$ is replaced at a time, and the sentences set aside are
listed in the order of the replacements, each given by $v$ and $\eta$. The text
leaves open which subformula is chosen; the claims are stated for every run of
the replacements that ends in a quantifier-free formula, and that such a run
exists is a claim of its own. Stating that one run exists is weaker than
reading "this turns $\varphi$ into a quantifier-free formula" for every
sequence of choices; the other claims hold for every run, so they need only
that one exists. The sentence set aside is the displayed conjunction, and that
it says the same as
$\forall u\, (\mathrm{P}_{\theta}(u) \leftrightarrow \theta)$ is a claim. The
sentence $\varphi$ is in $\mathrm{FO}^2[\mathrm{O}]$. That we are left with
such a sentence is stated for the conjuncts of the output of Step 3. A
structure *expands* to a structure over the old and the fresh names if the two
agree on the constants, on the distinguished symbols and on the old names; the
expansion is unique in that the fresh predicates of the sentences set aside
hold for the same elements in any two of them. Structures are finite and
non-empty.
-/

namespace Lax238815.QuantifierElimination

open Lax238815.Syntax Lax238815.Semantics Lax238815.OrderedStructures
open Lax238815.FaithfulSteps

/-- We are left with sentences without constants whose predicates have arity
`1` or `2`: this holds for every conjunct of the output of Step 3, which is
also free of counting quantifiers if the input is. -/
axiom left_with {ν κ : Type} [DecidableEq κ] (O : Set OrdSym) (φ : Formula ν κ)
    (hφ : φ ∈ (C2 O : Set (Formula ν κ))) (har : ∀ p ∈ φ.preds, p.2 = 1 ∨ p.2 = 2)
    (φ' : Formula (ν ⊕ κ) κ) (helim : ConstantElimination.Elim φ φ')
    (σ : Formula (ν ⊕ κ) κ) (hσ : σ = φ' ∨ σ ∈ ConstantElimination.Added φ) :
    σ ∈ (C2 O : Set (Formula (ν ⊕ κ) κ)) ∧ σ.UnaryBinary ∧
      (φ.CountingFree → σ.CountingFree)

/-- The names of the predicates of Step 4: the old names, and the name of the
fresh predicate `P_θ` for a formula `θ` over these names. -/
inductive Name (ν κ : Type)
  | old (P : ν)
  | sub (θ : Formula (Name ν κ) κ)

variable {ν κ : Type}

/-- The variable other than `v`. -/
def other : Var → Var
  | .x => .y
  | .y => .x

/-- An atom of the input over the names of Step 4: the old names are kept. -/
def oldAtom : Atom ν κ → Atom (Name ν κ) κ
  | .eq s t => .eq s t
  | .ord o s t => .ord o s t
  | .rel P ts => .rel (.old P) ts

/-- The input over the names of Step 4, with `∀` read as `¬∃¬`. -/
def start : Formula ν κ → Formula (Name ν κ) κ
  | .verum => .verum
  | .atom a => .atom (oldAtom a)
  | .neg φ => .neg (start φ)
  | .and φ ψ => .and (start φ) (start ψ)
  | .or φ ψ => .or (start φ) (start ψ)
  | .ex v φ => .ex v (start φ)
  | .all v φ => .neg (.ex v (.neg (start φ)))
  | .exGe n v φ => .exGe n v (start φ)

/-- The atom `P_θ(u)` for `θ = ∃v η`, where `u` is the variable other than
`v`. -/
def fresh (v : Var) (η : Formula (Name ν κ) κ) : Formula (Name ν κ) κ :=
  Formula.rel (Name.sub (.ex v η)) [Term.var (other v)]

/-- `Replace θ π ψ ψ'`: the formula `ψ'` is `ψ` with one occurrence of the
subformula `θ` replaced by `π`. Occurrences below `∀` and `∃^{≥ n}` are left out:
the formulas obtained from an `FO²`-sentence have no such quantifiers. -/
inductive Replace (θ π : Formula (Name ν κ) κ) :
    Formula (Name ν κ) κ → Formula (Name ν κ) κ → Prop
  | here : Replace θ π θ π
  | neg (ψ ψ' : Formula (Name ν κ) κ) (h : Replace θ π ψ ψ') :
      Replace θ π (.neg ψ) (.neg ψ')
  | andLeft (ψ ψ' ξ : Formula (Name ν κ) κ) (h : Replace θ π ψ ψ') :
      Replace θ π (.and ψ ξ) (.and ψ' ξ)
  | andRight (ψ ψ' ξ : Formula (Name ν κ) κ) (h : Replace θ π ψ ψ') :
      Replace θ π (.and ξ ψ) (.and ξ ψ')
  | orLeft (ψ ψ' ξ : Formula (Name ν κ) κ) (h : Replace θ π ψ ψ') :
      Replace θ π (.or ψ ξ) (.or ψ' ξ)
  | orRight (ψ ψ' ξ : Formula (Name ν κ) κ) (h : Replace θ π ψ ψ') :
      Replace θ π (.or ξ ψ) (.or ξ ψ')
  | ex (w : Var) (ψ ψ' : Formula (Name ν κ) κ) (h : Replace θ π ψ ψ') :
      Replace θ π (.ex w ψ) (.ex w ψ')

/-- `Run ψ φ₀ l`: starting from `ψ`, the replacements of subformulas
`θ = ∃v η` with `η` quantifier-free by `P_θ(u)` end in the quantifier-free
formula `φ₀`, and `l` lists the pairs `v, η` in the order of the
replacements. -/
inductive Run : Formula (Name ν κ) κ → Formula (Name ν κ) κ →
    List (Var × Formula (Name ν κ) κ) → Prop
  | done (ψ : Formula (Name ν κ) κ) (h : ψ.QuantifierFree) : Run ψ ψ []
  | step (ψ ψ' φ₀ : Formula (Name ν κ) κ) (v : Var) (η : Formula (Name ν κ) κ)
      (l : List (Var × Formula (Name ν κ) κ)) (hη : η.QuantifierFree)
      (hrep : Replace (.ex v η) (fresh v η) ψ ψ') (hrun : Run ψ' φ₀ l) :
      Run ψ φ₀ ((v, η) :: l)

/-- This turns `φ` into a quantifier-free formula `φ₀`: the replacements can
be carried out until no quantifier is left. -/
axiom turns_into_quantifier_free (O : Set OrdSym) (φ : Formula ν κ)
    (hφ : φ ∈ (FO2 O : Set (Formula ν κ))) (hub : φ.UnaryBinary) :
    ∃ (φ₀ : Formula (Name ν κ) κ) (l : List (Var × Formula (Name ν κ) κ)),
      Run (start φ) φ₀ l

/-- The sentence `∀u (P_θ(u) ↔ θ)` for `θ = ∃v η`. -/
def asideIff (p : Var × Formula (Name ν κ) κ) : Formula (Name ν κ) κ :=
  .all (other p.1) (Formula.iff (fresh p.1 p.2) (.ex p.1 p.2))

/-- The sentence set aside for `θ = ∃v η`:
`∀u∀v (η → P_θ(u)) ∧ ∀u∃v (P_θ(u) → η)`. -/
def aside (p : Var × Formula (Name ν κ) κ) : Formula (Name ν κ) κ :=
  .and (.all (other p.1) (.all p.1 (Formula.imp p.2 (fresh p.1 p.2))))
    (.all (other p.1) (.ex p.1 (Formula.imp (fresh p.1 p.2) p.2)))

/-- `𝔄'` expands `𝔄`: the two agree on the constants, on the distinguished
symbols and on the old names. -/
def Expands {A : Type} (𝔄 : Struct ν κ A) (𝔄' : Struct (Name ν κ) κ A) : Prop :=
  𝔄'.const = 𝔄.const ∧ 𝔄'.ord = 𝔄.ord ∧ ∀ P, 𝔄'.rel (.old P) = 𝔄.rel P

/-- `𝔄'` is a model of the sentences set aside. -/
def ModelsAside {A : Type} (𝔄' : Struct (Name ν κ) κ A)
    (l : List (Var × Formula (Name ν κ) κ)) : Prop :=
  ∀ p ∈ l, 𝔄'.Models (aside p)

/-- `𝔄'` is an ordered model of the output of Step 4: of `∀x∀y φ₀` and of the
sentences set aside. -/
def IsOutputModel {A : Type} (O : Set OrdSym) (φ₀ : Formula (Name ν κ) κ)
    (l : List (Var × Formula (Name ν κ) κ)) (𝔄' : Struct (Name ν κ) κ A) : Prop :=
  Ordered O 𝔄' ∧ 𝔄'.Models (.all .x (.all .y φ₀)) ∧ ModelsAside 𝔄' l

/-- The sentence `∀u (P_θ(u) ↔ θ)` says the same as the sentence set aside. -/
axiom aside_iff {A : Type} [Finite A] [Nonempty A] (𝔄' : Struct (Name ν κ) κ A)
    (p : Var × Formula (Name ν κ) κ) :
    𝔄'.Models (asideIff p) ↔ 𝔄'.Models (aside p)

/-- Every structure expands in exactly one way to a model of the sentences
set aside. -/
axiom unique_expansion {A : Type} [Finite A] [Nonempty A] (O : Set OrdSym)
    (φ : Formula ν κ) (hφ : φ ∈ (FO2 O : Set (Formula ν κ))) (hub : φ.UnaryBinary)
    (φ₀ : Formula (Name ν κ) κ) (l : List (Var × Formula (Name ν κ) κ))
    (hrun : Run (start φ) φ₀ l) (𝔄 : Struct ν κ A) :
    (∃ 𝔄' : Struct (Name ν κ) κ A, Expands 𝔄 𝔄' ∧ ModelsAside 𝔄' l) ∧
      ∀ 𝔄' 𝔄'' : Struct (Name ν κ) κ A,
        Expands 𝔄 𝔄' → ModelsAside 𝔄' l → Expands 𝔄 𝔄'' → ModelsAside 𝔄'' l →
          ∀ p ∈ l, ∀ a : A,
            𝔄'.rel (.sub (.ex p.1 p.2)) [a] ↔ 𝔄''.rel (.sub (.ex p.1 p.2)) [a]

/-- In an expansion to a model of the sentences set aside, `φ₀` is equivalent
to `φ`, whatever the values of `x` and `y`. -/
axiom equivalent_there {A : Type} [Finite A] [Nonempty A] (O : Set OrdSym)
    (φ : Formula ν κ) (hφ : φ ∈ (FO2 O : Set (Formula ν κ))) (hub : φ.UnaryBinary)
    (φ₀ : Formula (Name ν κ) κ) (l : List (Var × Formula (Name ν κ) κ))
    (hrun : Run (start φ) φ₀ l) (𝔄 : Struct ν κ A)
    (𝔄' : Struct (Name ν κ) κ A) (hexp : Expands 𝔄 𝔄') (hmod : ModelsAside 𝔄' l)
    (a b : A) :
    𝔄'.Sat (asg a b) φ₀ ↔ 𝔄.Sat (asg a b) φ

/-- The conjunction of `∀x∀y φ₀` and of the sentences set aside is a faithful
output. -/
axiom faithful_output (O : Set OrdSym) (φ : Formula ν κ)
    (hφ : φ ∈ (FO2 O : Set (Formula ν κ))) (hub : φ.UnaryBinary)
    (φ₀ : Formula (Name ν κ) κ) (l : List (Var × Formula (Name ν κ) κ))
    (hrun : Run (start φ) φ₀ l) :
    Faithful (fun A => ModelOn O A φ)
      (fun (_ : Unit) A => ∃ 𝔄' : Struct (Name ν κ) κ A, IsOutputModel O φ₀ l 𝔄')

end Lax238815.QuantifierElimination
