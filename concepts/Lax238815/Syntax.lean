import Mathlib.Data.Nat.Bits
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Lattice

/-!
---
title: Two-variable formulas
type: definition
---
The two-variable fragment $\mathrm{FO}^2$ of first-order logic uses only the
variables $x$ and $y$, and $|\varphi|$ is the size of $\varphi$. Our signatures
are finite and function-free, but may contain constants and predicates of any
arity. Among their symbols we single out a set $\mathrm{O}$ of *distinguished*
binary ones: each $\preceq_i$ denotes a linear order with strict part
$\prec_i$, and each $\mathrm{S}_i$ its successor relation. We write
$\mathrm{FO}^2[\mathrm{O}]$ for the $\mathrm{FO}^2$-sentences with
distinguished symbols in $\mathrm{O}$, and $\varphi[{\preceq}/{\preceq_i}]$ for
$\varphi$ with every $\preceq$ replaced by $\preceq_i$; indices are dropped if
only one occurs in $\mathrm{O}$.

Formulas are built over a type `ν` of names of predicates and a type `κ` of
constant symbols. A predicate symbol is a name together with an arity, the
number of terms it is applied to, so only finitely many symbols occur in a
formula. The signature of $\varphi$ consists of $\mathrm{O}$ and of the
predicate and constant symbols that occur in $\varphi$, as in the definition
of types. The distinguished symbols are indexed by natural numbers, and
$\mathrm{O}$ may be any set of them; where it has to be
finite, this is a hypothesis. Where the paper drops the index, $\preceq$ and
$\mathrm{S}$ are read as $\preceq_1$ and $\mathrm{S}_1$. The formulas defined
are those of the two-variable fragment with counting quantifiers,
$\mathrm{C}^2$, which the paper introduces in Section 4 as the extension of
$\mathrm{FO}^2$ by the counting quantifiers $\exists^{\geq n}$. The
connectives are $\top$, $\neg$, $\land$, $\lor$, and the quantifiers are
$\exists$, $\forall$ and $\exists^{\geq n}$; the connectives $\to$ and
$\leftrightarrow$ and the strict part $s \prec_i t$, which is
$s \preceq_i t \land \neg\, t \preceq_i s$, are abbreviations. A formula of
$\mathrm{FO}^2$ is one without counting quantifiers. The word *sentence*, for a
formula without free variables, is defined in the paper's next paragraph. The
size counts one for every occurrence of a variable, constant, predicate name,
distinguished symbol, equality sign, connective or quantifier, and the number
of binary digits of $n$ for the threshold of $\exists^{\geq n}$; an
abbreviation counts as its expansion, so
$|\varphi \leftrightarrow \psi| = 2|\varphi| + 2|\psi| + 5$ and
$|s \prec_i t| = 8$. Also defined here, for later use, are the formulas without
quantifiers, the formulas without constants whose predicates have arity $1$ or
$2$, and those without constants whose predicates are unary. The notation
$\varphi[{\preceq}/{\preceq_i}]$ is not defined here: no statement uses it.
-/

namespace Lax238815.Syntax

/-- The two variables. -/
inductive Var
  | x
  | y
  deriving DecidableEq

/-- A term is a variable or a constant symbol. -/
inductive Term (κ : Type)
  | var (v : Var)
  | const (c : κ)

/-- The distinguished binary symbols: `le i` is the symbol `⪯ᵢ` of a linear
order and `succ i` is the symbol `Sᵢ` of its successor relation. -/
inductive OrdSym
  | le (i : ℕ)
  | succ (i : ℕ)

/-- An atom: an equality, a distinguished symbol applied to two terms, or a
predicate name applied to a list of terms, whose length is its arity. -/
inductive Atom (ν κ : Type)
  | eq (s t : Term κ)
  | ord (o : OrdSym) (s t : Term κ)
  | rel (P : ν) (ts : List (Term κ))

/-- The formulas of the two-variable fragment with counting quantifiers. -/
inductive Formula (ν κ : Type)
  | verum
  | atom (a : Atom ν κ)
  | neg (φ : Formula ν κ)
  | and (φ ψ : Formula ν κ)
  | or (φ ψ : Formula ν κ)
  | ex (v : Var) (φ : Formula ν κ)
  | all (v : Var) (φ : Formula ν κ)
  | exGe (n : ℕ) (v : Var) (φ : Formula ν κ)

variable {ν κ : Type}

/-- The variable `x` as a term. -/
def Term.x : Term κ := .var .x

/-- The variable `y` as a term. -/
def Term.y : Term κ := .var .y

/-- The variables of a term. -/
def Term.vars : Term κ → Set Var
  | .var v => {v}
  | .const _ => ∅

/-- The constants of a term. -/
def Term.consts : Term κ → Set κ
  | .var _ => ∅
  | .const c => {c}

/-- The terms of an atom, in order. -/
def Atom.terms : Atom ν κ → List (Term κ)
  | .eq s t => [s, t]
  | .ord _ s t => [s, t]
  | .rel _ ts => ts

/-- The variables that occur in an atom. -/
def Atom.vars (a : Atom ν κ) : Set Var := {v | ∃ t ∈ a.terms, v ∈ t.vars}

/-- The constants that occur in an atom. -/
def Atom.consts (a : Atom ν κ) : Set κ := {c | ∃ t ∈ a.terms, c ∈ t.consts}

/-- The size of an atom. -/
def Atom.size : Atom ν κ → ℕ
  | .eq _ _ => 3
  | .ord _ _ _ => 3
  | .rel _ ts => 1 + ts.length

namespace Formula

/-- `φ → ψ`. -/
def imp (φ ψ : Formula ν κ) : Formula ν κ := .or (.neg φ) ψ

/-- `φ ↔ ψ`. -/
def iff (φ ψ : Formula ν κ) : Formula ν κ := .and (imp φ ψ) (imp ψ φ)

/-- The conjunction of a list of formulas; the empty conjunction is `⊤`. -/
def bigAnd : List (Formula ν κ) → Formula ν κ
  | [] => .verum
  | φ :: l => .and φ (bigAnd l)

/-- The disjunction of a list of formulas; the empty disjunction is `¬⊤`. -/
def bigOr : List (Formula ν κ) → Formula ν κ
  | [] => .neg .verum
  | φ :: l => .or φ (bigOr l)

/-- `s = t`. -/
def eq (s t : Term κ) : Formula ν κ := .atom (.eq s t)

/-- `s ⪯ᵢ t`. -/
def le (i : ℕ) (s t : Term κ) : Formula ν κ := .atom (.ord (.le i) s t)

/-- `s ≺ᵢ t`, the strict part of `⪯ᵢ`. -/
def lt (i : ℕ) (s t : Term κ) : Formula ν κ := .and (le i s t) (.neg (le i t s))

/-- `Sᵢ(s, t)`. -/
def succ (i : ℕ) (s t : Term κ) : Formula ν κ := .atom (.ord (.succ i) s t)

/-- `P(t₁, …, tₙ)`. -/
def rel (P : ν) (ts : List (Term κ)) : Formula ν κ := .atom (.rel P ts)

/-- The atoms that occur in a formula. -/
def atoms : Formula ν κ → Set (Atom ν κ)
  | .verum => ∅
  | .atom a => {a}
  | .neg φ => φ.atoms
  | .and φ ψ => φ.atoms ∪ ψ.atoms
  | .or φ ψ => φ.atoms ∪ ψ.atoms
  | .ex _ φ => φ.atoms
  | .all _ φ => φ.atoms
  | .exGe _ _ φ => φ.atoms

/-- The free variables of a formula. -/
def freeVars : Formula ν κ → Set Var
  | .verum => ∅
  | .atom a => a.vars
  | .neg φ => φ.freeVars
  | .and φ ψ => φ.freeVars ∪ ψ.freeVars
  | .or φ ψ => φ.freeVars ∪ ψ.freeVars
  | .ex v φ => φ.freeVars \ {v}
  | .all v φ => φ.freeVars \ {v}
  | .exGe _ v φ => φ.freeVars \ {v}

/-- A sentence is a formula without free variables. -/
def IsSentence (φ : Formula ν κ) : Prop := φ.freeVars = ∅

/-- A formula without counting quantifiers: a formula of `FO²`. -/
def CountingFree : Formula ν κ → Prop
  | .verum => True
  | .atom _ => True
  | .neg φ => φ.CountingFree
  | .and φ ψ => φ.CountingFree ∧ ψ.CountingFree
  | .or φ ψ => φ.CountingFree ∧ ψ.CountingFree
  | .ex _ φ => φ.CountingFree
  | .all _ φ => φ.CountingFree
  | .exGe _ _ _ => False

/-- A formula without quantifiers. -/
def QuantifierFree : Formula ν κ → Prop
  | .verum => True
  | .atom _ => True
  | .neg φ => φ.QuantifierFree
  | .and φ ψ => φ.QuantifierFree ∧ ψ.QuantifierFree
  | .or φ ψ => φ.QuantifierFree ∧ ψ.QuantifierFree
  | .ex _ _ => False
  | .all _ _ => False
  | .exGe _ _ _ => False

/-- The size `|φ|` of a formula. -/
def size : Formula ν κ → ℕ
  | .verum => 1
  | .atom a => a.size
  | .neg φ => 1 + φ.size
  | .and φ ψ => 1 + φ.size + ψ.size
  | .or φ ψ => 1 + φ.size + ψ.size
  | .ex _ φ => 2 + φ.size
  | .all _ φ => 2 + φ.size
  | .exGe n _ φ => 2 + (Nat.bits n).length + φ.size

/-- The predicate symbols of a formula: the names that occur in it, each with
the arity it is used with. -/
def preds (φ : Formula ν κ) : Set (ν × ℕ) := {p | ∃ ts, Atom.rel p.1 ts ∈ φ.atoms ∧ ts.length = p.2}

/-- The constant symbols of a formula. -/
def consts (φ : Formula ν κ) : Set κ := {c | ∃ a ∈ φ.atoms, c ∈ a.consts}

/-- The distinguished symbols of a formula. -/
def ordSyms (φ : Formula ν κ) : Set OrdSym := {o | ∃ s t, Atom.ord o s t ∈ φ.atoms}

/-- The formula has no constants, and its predicates have arity `1` or `2`. -/
def UnaryBinary (φ : Formula ν κ) : Prop :=
  φ.consts = ∅ ∧ ∀ p ∈ φ.preds, p.2 = 1 ∨ p.2 = 2

/-- The formula has no constants, and its predicates are unary. -/
def UnaryAuxiliary (φ : Formula ν κ) : Prop :=
  φ.consts = ∅ ∧ ∀ p ∈ φ.preds, p.2 = 1

end Formula

/-- `C²[O]`: the sentences of the two-variable fragment with counting
quantifiers whose distinguished symbols are in `O`. -/
def C2 (O : Set OrdSym) : Set (Formula ν κ) := {φ | φ.IsSentence ∧ φ.ordSyms ⊆ O}

/-- `FO²[O]`: the sentences of `C²[O]` without counting quantifiers. -/
def FO2 (O : Set OrdSym) : Set (Formula ν κ) := {φ | φ ∈ C2 O ∧ φ.CountingFree}

end Lax238815.Syntax
