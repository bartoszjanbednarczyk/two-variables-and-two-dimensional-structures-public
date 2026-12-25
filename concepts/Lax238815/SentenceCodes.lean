import Lax434930.PolynomialTime
import Lax238815.Syntax

/-!
---
title: Sentences as binary words
type: definition
---
A decision problem about sentences takes a sentence as its input. The input is
the sentence written as a word. Names of predicates and of constants are
natural numbers, and a formula is written in prefix notation over seventeen
*tokens*: one for $\top$, for each connective and each quantifier, for $x$ and
$y$, for a constant, for equality, for $\preceq_i$, for $\mathrm{S}_i$ and for
a predicate, the two binary digits, and a stop token. A number is written in
binary, least significant digit first, and ends with the stop token; the number
$0$ has no digits. An implication or an equivalence is written as the formula
that it abbreviates. A constant is its token followed by its number; $\preceq_i$
and $\mathrm{S}_i$ are their token followed by $i$ and the two terms; an atom
$\mathrm{P}(t_1, \ldots, t_n)$ is the token of predicates, the number of
$\mathrm{P}$, the terms, and the stop token; $\exists^{\geq n} v\, \varphi$ is
its token, the number $n$, the variable and $\varphi$. Every token is written
with five bits. The *code* of a sentence is the resulting binary word, and the
*decision problem* of a set of sentences is the set of the codes of its members.

A formula over other names is coded after its names have been numbered. The
paper does not fix an encoding of sentences.
-/

namespace Lax238815.SentenceCodes

open Lax434930.PolynomialTime Lax238815.Syntax

/-- The tokens of which the code of a formula consists. -/
inductive Token
  | verum
  | neg
  | and
  | or
  | ex
  | all
  | exGe
  | x
  | y
  | const
  | eq
  | le
  | succ
  | rel
  | zero
  | one
  | stop

/-- The number of a token. -/
def Token.index : Token → ℕ
  | .verum => 0
  | .neg => 1
  | .and => 2
  | .or => 3
  | .ex => 4
  | .all => 5
  | .exGe => 6
  | .x => 7
  | .y => 8
  | .const => 9
  | .eq => 10
  | .le => 11
  | .succ => 12
  | .rel => 13
  | .zero => 14
  | .one => 15
  | .stop => 16

/-- A token as five bits: its number in binary, most significant bit first. -/
def Token.bits (t : Token) : Word := [4, 3, 2, 1, 0].map fun i => t.index.testBit i

/-- A number: its binary digits, the least significant one first, and the stop
token. -/
def numTokens (n : ℕ) : List Token :=
  (Nat.bits n).map (fun b => if b then Token.one else Token.zero) ++ [Token.stop]

/-- The token of a variable. -/
def varToken : Var → Token
  | .x => .x
  | .y => .y

/-- The tokens of a term. -/
def termTokens : Term ℕ → List Token
  | .var v => [varToken v]
  | .const c => Token.const :: numTokens c

/-- The tokens of a distinguished symbol. -/
def ordTokens : OrdSym → List Token
  | .le i => Token.le :: numTokens i
  | .succ i => Token.succ :: numTokens i

/-- The tokens of an atom. -/
def atomTokens : Atom ℕ ℕ → List Token
  | .eq s t => Token.eq :: (termTokens s ++ termTokens t)
  | .ord o s t => ordTokens o ++ (termTokens s ++ termTokens t)
  | .rel P ts => Token.rel :: (numTokens P ++ (ts.flatMap termTokens ++ [Token.stop]))

/-- The tokens of a formula, in prefix notation. -/
def tokens : Formula ℕ ℕ → List Token
  | .verum => [Token.verum]
  | .atom a => atomTokens a
  | .neg φ => Token.neg :: tokens φ
  | .and φ ψ => Token.and :: (tokens φ ++ tokens ψ)
  | .or φ ψ => Token.or :: (tokens φ ++ tokens ψ)
  | .ex v φ => Token.ex :: varToken v :: tokens φ
  | .all v φ => Token.all :: varToken v :: tokens φ
  | .exGe n v φ => Token.exGe :: (numTokens n ++ varToken v :: tokens φ)

/-- The code of a formula: its tokens, five bits each. -/
def code (φ : Formula ℕ ℕ) : Word := (tokens φ).flatMap Token.bits

/-- The decision problem of the set `S` of sentences: the set of the codes of
its members. -/
def problem (S : Set (Formula ℕ ℕ)) : Language := {w | ∃ φ ∈ S, code φ = w}

variable {ν κ : Type}

/-- A term with its constants numbered by `g`. -/
def numberTerm (g : κ → ℕ) : Term κ → Term ℕ
  | .var v => .var v
  | .const c => .const (g c)

/-- An atom with its predicate names numbered by `f` and its constants by
`g`. -/
def numberAtom (f : ν → ℕ) (g : κ → ℕ) : Atom ν κ → Atom ℕ ℕ
  | .eq s t => .eq (numberTerm g s) (numberTerm g t)
  | .ord o s t => .ord o (numberTerm g s) (numberTerm g t)
  | .rel P ts => .rel (f P) (ts.map (numberTerm g))

/-- A formula with its predicate names numbered by `f` and its constants by
`g`. -/
def number (f : ν → ℕ) (g : κ → ℕ) : Formula ν κ → Formula ℕ ℕ
  | .verum => .verum
  | .atom a => .atom (numberAtom f g a)
  | .neg φ => .neg (number f g φ)
  | .and φ ψ => .and (number f g φ) (number f g ψ)
  | .or φ ψ => .or (number f g φ) (number f g ψ)
  | .ex v φ => .ex v (number f g φ)
  | .all v φ => .all v (number f g φ)
  | .exGe n v φ => .exGe n v (number f g φ)

end Lax238815.SentenceCodes
