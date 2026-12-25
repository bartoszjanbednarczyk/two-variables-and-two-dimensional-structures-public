import Lax238815.Machines
import Lax238815.DecisionProblems

/-!
---
title: Alternating exponential time is exponential space
type: theorem
---
$\mathrm{AExpTime} = \mathrm{ExpSpace}$.

A language of binary words is in $\mathrm{AExpTime}$ if, for some $k \geq 1$,
some alternating Turing machine with a single tape works in time $2^{n^k}$ on
all words of length $n$ over its tape alphabet, and accepts a binary word if and
only if it is in the language. The two bits are two distinct letters of the
machine other than the blank. Only the equality is stated: that one such machine
has an $\mathrm{ExpSpace}$-hard acceptance problem, as the paper goes on to say,
is not.
-/

namespace Lax238815.AlternatingTime

open Lax434930.PolynomialTime
open Lax238815.Machines Lax238815.DecisionProblems

/-- `AExpTime`: the languages accepted by an alternating machine that works in
time `2^(n^k)` for some `k ≥ 1`. -/
def AEXPTIME : Set Language :=
  {A | ∃ (M : ATM) (ι : Bool ↪ M.Letter) (k : ℕ),
    1 ≤ k ∧ (∀ b, ι b ≠ M.blank) ∧ M.WorksInTime (fun n => 2 ^ (n ^ k)) ∧
      ∀ w : Word, w ∈ A ↔ M.Accepts (w.map ι)}

/-- `AExpTime = ExpSpace`. -/
axiom alternating_time : AEXPTIME = EXPSPACE

end Lax238815.AlternatingTime
