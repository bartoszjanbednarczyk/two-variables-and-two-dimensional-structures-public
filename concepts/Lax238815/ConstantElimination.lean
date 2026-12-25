import Lax238815.ArityReduction
import Lax238815.EqualConstants

/-!
---
title: Eliminating constants
type: observation
---
Step 3 of the reduction to Scott normal form. Now every predicate has arity
$1$ or $2$, so an atom with a constant lacks at least one of the variables. For
every constant $c$ we take a fresh unary predicate $\mathrm{P}_{c}$, which is
to hold for $c$ only. As long as some atom $\gamma$ contains a constant $c$, we
replace $\gamma$ by $\exists u\, (\mathrm{P}_{c}(u) \land \gamma')$, where
$u \in \{x, y\}$ does not occur in $\gamma$, and $\gamma'$ is $\gamma$ with $c$
replaced by $u$. Finally, we add the conjuncts $\exists x\, \mathrm{P}_{c}(x)$
and $\forall x \forall y\, (\mathrm{P}_{c}(x) \land \mathrm{P}_{c}(y) \to
x = y)$ for all constants $c$, and
$\forall x\, \neg(\mathrm{P}_{c}(x) \land \mathrm{P}_{d}(x))$ for all distinct
$c$ and $d$. In every model of these conjuncts, we can read off the constants
from the predicates $\mathrm{P}_{c}$, so the step is faithful.

The fresh predicate $\mathrm{P}_{c}$ has the constant $c$ as its name; the old
names are kept. The current sentence $\varphi$ may use counting quantifiers,
its constants are those that the step speaks of, and its models are the ordered
ones in which distinct constants denote distinct elements, as required from
Step 1 on. The text leaves open which constant of an atom is replaced first and
which variable is taken when the atom has none; the faithfulness claim is stated
for every outcome of these choices, which may differ between two occurrences of
the same atom. That there is an outcome, that is, that the replacements can be
made until no atom contains a constant, is stated for every $\varphi$ whose
predicates have arity $1$ or $2$. An ordered model of the output is an ordered
structure that satisfies all its conjuncts. The step is faithful for one-element
domains as well. That the constants can be read off says that every
$\mathrm{P}_{c}$ holds for exactly one element, and for no element together with
another $\mathrm{P}_{d}$. That every predicate now has arity $1$ or $2$ is stated
for the conjuncts of the output of Step 2. That an atom with a constant lacks a
variable is stated for every atom over the predicates of $\varphi$, so also for
the atoms that arise during the replacements.
-/

namespace Lax238815.ConstantElimination

open Lax238815.Syntax Lax238815.Semantics Lax238815.OrderedStructures
open Lax238815.FaithfulSteps Lax238815.EqualConstants

variable {ν κ : Type}

/-- After Step 2, every predicate has arity `1` or `2`: this holds for `φ̂` and
for every sentence `(♥)`. -/
axiom now_arity (φ : Formula ν κ) :
    (∀ p ∈ (ArityReduction.hat φ).preds, p.2 = 1 ∨ p.2 = 2) ∧
      ∀ (γ : Atom ν κ) (ρ : Var → Term κ),
        ∀ p ∈ (ArityReduction.heart γ ρ).preds, p.2 = 1 ∨ p.2 = 2

/-- If every predicate has arity `1` or `2`, then an atom with a constant
lacks at least one of the variables. The atom need not occur in `φ`: it is
enough that its predicate, if it has one, is a predicate of `φ` with that
number of arguments. -/
axiom lacks_variable (φ : Formula ν κ) (har : ∀ p ∈ φ.preds, p.2 = 1 ∨ p.2 = 2)
    (γ : Atom ν κ) (hγ : ∀ P ts, γ = Atom.rel P ts → (P, ts.length) ∈ φ.preds)
    (c : κ) (hc : c ∈ γ.consts) :
    ∃ u : Var, u ∉ γ.vars

/-- A term with the constant `c` replaced by the variable `u`. -/
def replTerm [DecidableEq κ] (c : κ) (u : Var) : Term κ → Term κ
  | .var v => .var v
  | .const d => if d = c then .var u else .const d

/-- `γ'`: the atom `γ` with the constant `c` replaced by the variable `u`. -/
def replAtom [DecidableEq κ] (c : κ) (u : Var) : Atom ν κ → Atom ν κ
  | .eq s t => .eq (replTerm c u s) (replTerm c u t)
  | .ord o s t => .ord o (replTerm c u s) (replTerm c u t)
  | .rel P ts => .rel P (ts.map (replTerm c u))

/-- An atom of the input in the output: the old names are kept. -/
def oldAtom : Atom ν κ → Atom (ν ⊕ κ) κ
  | .eq s t => .eq s t
  | .ord o s t => .ord o s t
  | .rel P ts => .rel (Sum.inl P) ts

/-- The atom `P_c(u)` of the fresh unary predicate `P_c`. -/
def mark (c : κ) (u : Var) : Formula (ν ⊕ κ) κ :=
  Formula.rel (Sum.inr c) [Term.var u]

/-- `ElimAtom γ ψ`: the formula `ψ` is obtained from the atom `γ` by
replacing, as long as the atom at hand contains a constant `c`, this atom by
`∃u (P_c(u) ∧ γ')`, where `u` does not occur in it. -/
inductive ElimAtom [DecidableEq κ] : Atom ν κ → Formula (ν ⊕ κ) κ → Prop
  | done (γ : Atom ν κ) (h : γ.consts = ∅) : ElimAtom γ (.atom (oldAtom γ))
  | step (γ : Atom ν κ) (c : κ) (u : Var) (ψ : Formula (ν ⊕ κ) κ)
      (hc : c ∈ γ.consts) (hu : u ∉ γ.vars) (h : ElimAtom (replAtom c u γ) ψ) :
      ElimAtom γ (.ex u (.and (mark c u) ψ))

/-- `Elim φ φ'`: the formula `φ'` is obtained from `φ` by eliminating the
constants from every atom. -/
inductive Elim [DecidableEq κ] : Formula ν κ → Formula (ν ⊕ κ) κ → Prop
  | verum : Elim .verum .verum
  | atom (γ : Atom ν κ) (ψ : Formula (ν ⊕ κ) κ) (h : ElimAtom γ ψ) : Elim (.atom γ) ψ
  | neg (φ : Formula ν κ) (φ' : Formula (ν ⊕ κ) κ) (h : Elim φ φ') : Elim (.neg φ) (.neg φ')
  | and (φ ψ : Formula ν κ) (φ' ψ' : Formula (ν ⊕ κ) κ) (h₁ : Elim φ φ') (h₂ : Elim ψ ψ') :
      Elim (.and φ ψ) (.and φ' ψ')
  | or (φ ψ : Formula ν κ) (φ' ψ' : Formula (ν ⊕ κ) κ) (h₁ : Elim φ φ') (h₂ : Elim ψ ψ') :
      Elim (.or φ ψ) (.or φ' ψ')
  | ex (v : Var) (φ : Formula ν κ) (φ' : Formula (ν ⊕ κ) κ) (h : Elim φ φ') :
      Elim (.ex v φ) (.ex v φ')
  | all (v : Var) (φ : Formula ν κ) (φ' : Formula (ν ⊕ κ) κ) (h : Elim φ φ') :
      Elim (.all v φ) (.all v φ')
  | exGe (n : ℕ) (v : Var) (φ : Formula ν κ) (φ' : Formula (ν ⊕ κ) κ) (h : Elim φ φ') :
      Elim (.exGe n v φ) (.exGe n v φ')

/-- Step 3 can be carried out: if every predicate of `φ` has arity `1` or `2`,
then the replacements can be made until no atom contains a constant, that is,
some formula `φ'` is obtained from `φ` by eliminating the constants from every
atom. -/
axiom elim_exists [DecidableEq κ] (φ : Formula ν κ)
    (har : ∀ p ∈ φ.preds, p.2 = 1 ∨ p.2 = 2) :
    ∃ φ' : Formula (ν ⊕ κ) κ, Elim φ φ'

/-- The conjunct `∃x P_c(x)`. -/
def someMark (c : κ) : Formula (ν ⊕ κ) κ := .ex .x (mark c .x)

/-- The conjunct `∀x∀y (P_c(x) ∧ P_c(y) → x = y)`. -/
def oneMark (c : κ) : Formula (ν ⊕ κ) κ :=
  .all .x (.all .y (Formula.imp (.and (mark c .x) (mark c .y)) (Formula.eq Term.x Term.y)))

/-- The conjunct `∀x ¬(P_c(x) ∧ P_d(x))`. -/
def apartMarks (c d : κ) : Formula (ν ⊕ κ) κ :=
  .all .x (.neg (.and (mark c .x) (mark d .x)))

/-- The conjuncts added at the end of Step 3 for the constants of `φ`. -/
def Added (φ : Formula ν κ) : Set (Formula (ν ⊕ κ) κ) :=
  {σ | (∃ c ∈ φ.consts, σ = someMark c ∨ σ = oneMark c) ∨
    ∃ c ∈ φ.consts, ∃ d ∈ φ.consts, c ≠ d ∧ σ = apartMarks c d}

/-- `𝔅` is an ordered model of the output of Step 3 for `φ`, where `φ'` is
`φ` with the constants eliminated from its atoms. -/
def IsOutputModel {B : Type} (O : Set OrdSym) (φ : Formula ν κ) (φ' : Formula (ν ⊕ κ) κ)
    (𝔅 : Struct (ν ⊕ κ) κ B) : Prop :=
  Ordered O 𝔅 ∧ 𝔅.Models φ' ∧ ∀ σ ∈ Added φ, 𝔅.Models σ

/-- In every model of the added conjuncts, the constants can be read off from
the predicates `P_c`: every `P_c` holds for exactly one element, and these
elements differ for distinct constants. -/
axiom read_off {B : Type} [Finite B] [Nonempty B] (φ : Formula ν κ)
    (𝔅 : Struct (ν ⊕ κ) κ B) (h𝔅 : ∀ σ ∈ Added φ, 𝔅.Models σ) :
    (∀ c ∈ φ.consts, ∃! b : B, 𝔅.rel (Sum.inr c) [b]) ∧
      ∀ c ∈ φ.consts, ∀ d ∈ φ.consts, c ≠ d →
        ¬ ∃ b : B, 𝔅.rel (Sum.inr c) [b] ∧ 𝔅.rel (Sum.inr d) [b]

/-- Step 3 is faithful, for one-element domains as well: the input has an
ordered model with domain `A` in which distinct constants denote distinct
elements if and only if the output has an ordered model with domain `A`. -/
axiom constant_elimination [DecidableEq κ] (O : Set OrdSym) (φ : Formula ν κ)
    (hφ : φ ∈ (C2 O : Set (Formula ν κ))) (har : ∀ p ∈ φ.preds, p.2 = 1 ∨ p.2 = 2)
    (φ' : Formula (ν ⊕ κ) κ) (helim : Elim φ φ') :
    FaithfulFrom 1 (fun A => DistinctModelOn O A φ)
      (fun (_ : Unit) A => ∃ 𝔅 : Struct (ν ⊕ κ) κ A, IsOutputModel O φ φ' 𝔅)

end Lax238815.ConstantElimination
