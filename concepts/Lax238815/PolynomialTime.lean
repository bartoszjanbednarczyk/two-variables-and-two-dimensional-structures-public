import Mathlib.Computability.TuringMachine.Computable
import Lax434930.PolynomialTime
import Lax434930.Certificates

/-!
---
title: Polynomial-time functions, procedures and reductions
type: definition
---
We assume familiarity with first-order logic, computability and complexity.

Of complexity, the statements use the following notions, in their standard
meaning. A function from words to words is *computable in polynomial time* if
a deterministic Turing machine computes it within $p(n)$ steps on inputs of
length $n$, for some polynomial $p$. A *nondeterministic polynomial-time
procedure* is a polynomial-time computable function of the input and of a
string of guessed bits whose length is polynomially bounded in the length of
the input; a *run* on an input is such a string, and its *output* is the value
of the function. A *polynomial-time reduction* from a language $A$ to a
language $B$ is a polynomial-time computable function $f$ with $w \in A$ if
and only if $f(w) \in B$. A language is *hard* for a class if every language of
the class reduces to it, and *complete* if it is also in the class.
The machines are the Turing machines of mathlib, with finitely many stacks,
and words are lists of letters. Classes consist of languages of binary words,
as in the archive's library of classical complexity classes (lax-434930), whose
pairing of an input with a guess is used; the classes themselves are defined
with the decision problems, except $\mathrm{AExpTime}$, which is defined with
the theorem $\mathrm{AExpTime} = \mathrm{ExpSpace}$. Reductions may lead to
languages over any alphabet.
-/

namespace Lax238815.PolynomialTime

open Lax434930.PolynomialTime Lax434930.Certificates

/-- The function `f` from words to words is computable in polynomial time. -/
def PolyTime {Γ Δ : Type} (f : List Γ → List Δ) : Prop :=
  Nonempty (Turing.TM2ComputableInPolyTime id id f)

/-- A nondeterministic polynomial-time procedure. -/
structure Procedure where
  /-- The function applied to the input paired with the guessed bits. -/
  compute : Word → Word
  /-- The function is computable in polynomial time. -/
  polyTime : PolyTime compute
  /-- The bound on the number of guessed bits. -/
  bound : Polynomial ℕ

/-- `y` is a run of the procedure on the input `x`: a string of at most
`bound(|x|)` guessed bits. -/
def Procedure.IsRun (T : Procedure) (x y : Word) : Prop :=
  y.length ≤ T.bound.eval x.length

/-- The output of the run `y` on the input `x`. -/
def Procedure.output (T : Procedure) (x y : Word) : Word := T.compute (pair x y)

/-- `A` reduces to `B` in polynomial time. -/
def Reduces {Γ Δ : Type} (A : Set (List Γ)) (B : Set (List Δ)) : Prop :=
  ∃ f : List Γ → List Δ, PolyTime f ∧ ∀ w, w ∈ A ↔ f w ∈ B

/-- `B` is hard for the class `C`: every language of `C` reduces to `B`. -/
def Hard (C : Set Language) {Γ : Type} (B : Set (List Γ)) : Prop :=
  ∀ A ∈ C, Reduces A B

/-- `B` is complete for the class `C`: it belongs to `C` and is hard for
it. -/
def Complete (C : Set Language) (B : Language) : Prop :=
  B ∈ C ∧ Hard C B

end Lax238815.PolynomialTime
