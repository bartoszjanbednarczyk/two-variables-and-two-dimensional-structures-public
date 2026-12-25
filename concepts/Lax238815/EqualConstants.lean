import Lax238815.FaithfulSteps

/-!
---
title: Guessing which constants are equal
type: observation
---
Step 1 of the reduction to Scott normal form. We guess which constants of
$\varphi$ denote the same element, that is, an equivalence relation on them,
and replace every constant by a fixed representative of its class. As every
structure matches exactly one guess, this is faithful even if we require that
distinct constants of the output denote distinct elements.

A guess together with its representatives is a map $r$ on the constants of
$\varphi$ with $r(r(c)) = r(c)$: the classes are the sets of constants with the
same image, and $r(c)$ is the representative of the class of $c$. The sentence
$\varphi$ may use counting quantifiers, and the step is faithful for one-element
domains as well, as the paper needs for the corollary of its appendix on Scott
normal form, whose proof runs Steps 1 to 3 on sentences with counting
quantifiers. A structure *matches* a guess if two constants of $\varphi$ denote
the same element exactly when they are in the same class, and two guesses count
as one if they have the same classes.
-/

namespace Lax238815.EqualConstants

open Lax238815.Syntax Lax238815.Semantics Lax238815.OrderedStructures
open Lax238815.FaithfulSteps

variable {ν κ : Type}

/-- A term with every constant `c` replaced by `r c`. -/
def renTerm (r : κ → κ) : Term κ → Term κ
  | .var v => .var v
  | .const c => .const (r c)

/-- An atom with every constant `c` replaced by `r c`. -/
def renAtom (r : κ → κ) : Atom ν κ → Atom ν κ
  | .eq s t => .eq (renTerm r s) (renTerm r t)
  | .ord o s t => .ord o (renTerm r s) (renTerm r t)
  | .rel P ts => .rel P (ts.map (renTerm r))

/-- The output of Step 1 for the guess `r`: the formula with every constant
`c` replaced by its representative `r c`. -/
def ren (r : κ → κ) : Formula ν κ → Formula ν κ
  | .verum => .verum
  | .atom a => .atom (renAtom r a)
  | .neg φ => .neg (ren r φ)
  | .and φ ψ => .and (ren r φ) (ren r ψ)
  | .or φ ψ => .or (ren r φ) (ren r ψ)
  | .ex v φ => .ex v (ren r φ)
  | .all v φ => .all v (ren r φ)
  | .exGe n v φ => .exGe n v (ren r φ)

/-- A guess for `φ`, with its representatives: a map that sends every constant
of `φ` to a constant of `φ` in its class, the classes being the sets of
constants with the same image. -/
def IsGuess (φ : Formula ν κ) (r : κ → κ) : Prop :=
  ∀ c ∈ φ.consts, r c ∈ φ.consts ∧ r (r c) = r c

/-- `φ` has an ordered model with domain `A` in which distinct constants of
`φ` denote distinct elements. -/
def DistinctModelOn (O : Set OrdSym) (A : Type) (φ : Formula ν κ) : Prop :=
  ∃ 𝔄 : Struct ν κ A, Ordered O 𝔄 ∧ 𝔄.Models φ ∧
    ∀ c ∈ φ.consts, ∀ d ∈ φ.consts, 𝔄.const c = 𝔄.const d → c = d

/-- A structure matches the guess `r`: two constants of `φ` denote the same
element exactly when they are in the same class. -/
def Matches {A : Type} (φ : Formula ν κ) (𝔄 : Struct ν κ A) (r : κ → κ) : Prop :=
  ∀ c ∈ φ.consts, ∀ d ∈ φ.consts, r c = r d ↔ 𝔄.const c = 𝔄.const d

/-- Every structure matches exactly one guess: it matches some guess, and any
two guesses that it matches have the same classes. -/
axiom exactly_one_guess {A : Type} (φ : Formula ν κ) (𝔄 : Struct ν κ A) :
    (∃ r : κ → κ, IsGuess φ r ∧ Matches φ 𝔄 r) ∧
      ∀ r r' : κ → κ, Matches φ 𝔄 r → Matches φ 𝔄 r' →
        ∀ c ∈ φ.consts, ∀ d ∈ φ.consts, r c = r d ↔ r' c = r' d

/-- Step 1 is faithful, for one-element domains as well, even if distinct
constants of the output have to denote distinct elements. -/
axiom equal_constants (O : Set OrdSym) (φ : Formula ν κ)
    (hφ : φ ∈ (C2 O : Set (Formula ν κ))) :
    FaithfulFrom 1 (fun A => ModelOn O A φ)
      (fun (r : {r : κ → κ // IsGuess φ r}) A => DistinctModelOn O A (ren r.1 φ))

end Lax238815.EqualConstants
