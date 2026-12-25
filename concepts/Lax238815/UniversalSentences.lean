import Lax238815.Syntax

/-!
---
title: Universal sentences and negative occurrences
type: definition
---
A sentence is *universal* if its negation normal form has no existential
quantifier, and *equality-free* if none of its atoms is an equality;
$\downarrow^{+}$ *occurs only negatively* in it if, in its negation normal
form, it occurs only in literals $\neg(t \downarrow^{+} t')$ with
$t, t' \in \{x, y\}$.

Negative occurrence is defined for any predicate name $\mathrm{P}$ in place of
$\downarrow^{+}$, applied to any number of terms, all of which must be
variables. The negation normal form
is not built: an occurrence is positive or negative according to the number of
negations above it, a quantifier $\exists$ under an odd number of negations
counts as $\forall$, and conversely; implications and equivalences are read as
the formulas that they abbreviate. The three notions are defined for all
formulas; a formula with a counting quantifier is not universal, and no
predicate occurs only negatively in it.
-/

namespace Lax238815.UniversalSentences

open Lax238815.Syntax

variable {ν κ : Type}

/-- `NoExists pos φ`: the negation normal form of `φ`, if `pos` is `true`, or
of `¬φ`, if `pos` is `false`, has no existential quantifier. -/
def NoExists : Bool → Formula ν κ → Prop
  | _, .verum => True
  | _, .atom _ => True
  | pos, .neg φ => NoExists (!pos) φ
  | pos, .and φ ψ => NoExists pos φ ∧ NoExists pos ψ
  | pos, .or φ ψ => NoExists pos φ ∧ NoExists pos ψ
  | pos, .ex _ φ => pos = false ∧ NoExists pos φ
  | pos, .all _ φ => pos = true ∧ NoExists pos φ
  | _, .exGe _ _ _ => False

/-- `φ` is universal: its negation normal form has no existential
quantifier. -/
def Universal (φ : Formula ν κ) : Prop := NoExists true φ

/-- `OnlyNegAt P pos φ`: in the negation normal form of `φ`, if `pos` is
`true`, or of `¬φ`, if `pos` is `false`, the predicate `P` occurs only in
negated atoms, whose terms are variables. -/
def OnlyNegAt (P : ν) : Bool → Formula ν κ → Prop
  | _, .verum => True
  | pos, .atom (.rel P' ts) => P' = P → pos = false ∧ ∀ t ∈ ts, ∃ v, t = Term.var v
  | _, .atom _ => True
  | pos, .neg φ => OnlyNegAt P (!pos) φ
  | pos, .and φ ψ => OnlyNegAt P pos φ ∧ OnlyNegAt P pos ψ
  | pos, .or φ ψ => OnlyNegAt P pos φ ∧ OnlyNegAt P pos ψ
  | pos, .ex _ φ => OnlyNegAt P pos φ
  | pos, .all _ φ => OnlyNegAt P pos φ
  | _, .exGe _ _ _ => False

/-- The predicate `P` occurs only negatively in `φ`. -/
def OnlyNegatively (P : ν) (φ : Formula ν κ) : Prop := OnlyNegAt P true φ

/-- `φ` is equality-free: no atom of `φ` is an equality. -/
def EqualityFree (φ : Formula ν κ) : Prop := ∀ s t, Atom.eq s t ∉ φ.atoms

end Lax238815.UniversalSentences
