import Lax238815.ScottNormalForm
import Lax238815.SentenceCodes
import Lax238815.PolynomialTime

/-!
---
title: Reduction to Scott normal form
type: fact
---
There is a nondeterministic polynomial-time procedure that, given an
$\mathrm{FO}^2[\mathrm{O}]$-sentence $\varphi$, outputs an
$\mathrm{FO}^2[\mathrm{O}]$-sentence $\psi$ in Scott normal form and of
polynomial size, such that $\varphi$ has a finite ordered model if and only if
some run outputs a $\psi$ that does.

The set $\mathrm{O}$ is finite, and the procedure and the constants below may
depend on it. The procedure works on the codes of
sentences. Every run on the code of $\varphi$ outputs the code of a sentence
$\psi$ as in the statement, with $|\psi| \leq c \cdot |\varphi|^d$ for
constants $c$ and $d$ that do not depend on $\varphi$.
-/

namespace Lax238815.Scott

open Lax434930.PolynomialTime
open Lax238815.Syntax Lax238815.OrderedStructures Lax238815.ScottNormalForm
open Lax238815.SentenceCodes Lax238815.PolynomialTime

/-- Fact 2.1. -/
axiom scott (O : Set OrdSym) (hO : O.Finite) :
    ∃ (T : Procedure) (c d : ℕ),
      ∀ φ : Formula ℕ ℕ, φ ∈ (FO2 O : Set (Formula ℕ ℕ)) →
        (∀ y, T.IsRun (code φ) y →
          ∃ ψ : Formula ℕ ℕ, T.output (code φ) y = code ψ ∧
            InNormalForm O ψ ∧ ψ.size ≤ c * φ.size ^ d) ∧
        (FinSat O φ ↔
          ∃ (y : Word) (ψ : Formula ℕ ℕ),
            T.IsRun (code φ) y ∧ T.output (code φ) y = code ψ ∧ FinSat O ψ)

end Lax238815.Scott
