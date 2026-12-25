import Lax238815.RunFormula
import Lax238815.SentenceCodes
import Lax238815.PolynomialTime

/-!
---
title: The sentence encoding runs is computable in polynomial time
type: claim
---
Clearly, $\varphi_{\mathcal{M},u}$ is computable in time polynomial in
$|\mathcal{M}|$ and $\mathrm{N}$. As $\mathcal{M}$ is fixed, and $k$ and $r$
do not depend on $u$, this time is polynomial in $n$.

The claim is stated in two parts. First, the size of
$\varphi_{\mathcal{M},u}$ is at most
$c \cdot (s + l + n + \mathrm{N} + 1)^d$, where $s$ and $l$ are the numbers of
states and of letters of $\mathcal{M}$, $n$ is the length of $u$, and the
constants $c$ and $d$ do not depend on $\mathcal{M}$, on the order of its
transitions, on the state $q_{\mathrm{rej}}$, on $u$ or on $\mathrm{N}$. The
number $\mathrm{N}$ is a parameter of the sentence; for $\mathrm{N} = n^k + r$
the bound is polynomial in $s$, $l$ and $n$, for fixed $k$ and $r$. Second, for
a fixed machine and fixed $k$ and $r$, the function that maps $u$ to the code
of $\varphi_{\mathcal{M},u}$ with $\mathrm{N} = n^k + r$ is computable in
polynomial time, for a suitable numbering of the predicate names of the
sentence. That the time is polynomial in $|\mathcal{M}|$ as well is not stated:
in terms of $\mathcal{M}$, only the size is bounded, polynomially in $s$ and $l$.
Under the same numbering, the code of $\varphi_{\mathrm{tree}}$ with
$\mathrm{N} = n^k + r$ is computable from $u$ in polynomial time as well, so
that the two codes together give the code of
$\varphi_{\mathrm{tree}} \land \varphi_{\mathcal{M},u}$, the sentence of items
(ii) and (iii) of Lemma 5.3, whose code the statement of that lemma computes
here. The paper states computability only for $\varphi_{\mathcal{M},u}$; for the
conjunction it is used in the proof of Theorem 5.1.
The sentence is defined for every machine, so the machine need not be
normalised.
-/

namespace Lax238815.RunFormulaSize

open Lax238815.Syntax Lax238815.Machines Lax238815.RunFormula Lax238815.TreeFormula
open Lax238815.ConfigurationTree Lax238815.SentenceCodes Lax238815.PolynomialTime

/-- The size of `φ_{M,u}` is polynomial in the numbers of states and letters
of `M`, in the length of `u` and in `N`. -/
axiom phi_run_size :
    ∃ c d : ℕ, ∀ (M : ATM) (t₁ t₂ : M.State → M.Letter → M.Transition) (rej : M.State)
      (u : List M.Letter) (N : ℕ),
      (phiRun M t₁ t₂ rej u N).size ≤
        c * (M.numStates + M.numLetters + u.length + N + 1) ^ d

/-- For a fixed machine and fixed `k` and `r`, the code of `φ_{M,u}` with
`N = n^k + r` is computable from `u` in polynomial time, for some injective
numbering of the names; under the same numbering, so is the code of `φ_tree`
with the same `N`. -/
axiom phi_run_polyTime (M : ATM) (t₁ t₂ : M.State → M.Letter → M.Transition)
    (rej : M.State) (k r : ℕ) :
    ∃ e : Name (Aux M) → ℕ, Function.Injective e ∧
      PolyTime (fun u : List M.Letter =>
        code (number e Empty.elim (phiRun M t₁ t₂ rej u (u.length ^ k + r)))) ∧
      PolyTime (fun u : List M.Letter =>
        code (number e Empty.elim (phiTree (u.length ^ k + r) : Fm (Aux M))))

end Lax238815.RunFormulaSize
