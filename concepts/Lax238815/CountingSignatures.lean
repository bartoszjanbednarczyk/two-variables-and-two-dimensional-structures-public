import Lax238815.OrderedStructures
import Lax238815.SentenceCodes
import Lax238815.PolynomialTime
import Lax238815.Numbering

/-!
---
title: Eliminating constants and predicates of arity other than 1 and 2, with counting
type: corollary
---
There is a nondeterministic polynomial-time procedure that, given a
$\mathrm{C}^2[\mathrm{O}]$-sentence $\varphi$, outputs a
$\mathrm{C}^2[\mathrm{O}]$-sentence $\psi$ without constants whose predicates
have arity $1$ or $2$, such that $\varphi$ has a finite ordered model if and
only if some run outputs a $\psi$ that does. Hence finite satisfiability of
$\mathrm{C}^2[\{\preceq, \mathrm{S}\}]$ is decidable over arbitrary relational
signatures with constants.

The set $\mathrm{O}$ is finite, and the procedure works on the codes of
sentences, as in the reduction to Scott normal form: every run on the code of
$\varphi$ outputs the code of a sentence $\psi$ as in the statement. The
symbols $\preceq$ and $\mathrm{S}$ are $\preceq_1$ and $\mathrm{S}_1$.
-/

namespace Lax238815.CountingSignatures

open Lax434930.PolynomialTime
open Lax238815.Syntax Lax238815.OrderedStructures
open Lax238815.SentenceCodes Lax238815.PolynomialTime Lax238815.Numbering

/-- Corollary A.2, the procedure. -/
axiom counting_signatures (O : Set OrdSym) (hO : O.Finite) :
    ∃ T : Procedure,
      ∀ φ : Formula ℕ ℕ, φ ∈ (C2 O : Set (Formula ℕ ℕ)) →
        (∀ y, T.IsRun (code φ) y →
          ∃ ψ : Formula ℕ ℕ, T.output (code φ) y = code ψ ∧
            ψ ∈ (C2 O : Set (Formula ℕ ℕ)) ∧ ψ.UnaryBinary) ∧
        (FinSat O φ ↔
          ∃ (y : Word) (ψ : Formula ℕ ℕ),
            T.IsRun (code φ) y ∧ T.output (code φ) y = code ψ ∧ FinSat O ψ)

/-- Corollary A.2, decidability. -/
axiom counting_finsat_decidable :
    DecidableSet {φ : Formula ℕ ℕ |
      φ ∈ (C2 {OrdSym.le 1, OrdSym.succ 1} : Set (Formula ℕ ℕ)) ∧
        FinSat {OrdSym.le 1, OrdSym.succ 1} φ}

end Lax238815.CountingSignatures
