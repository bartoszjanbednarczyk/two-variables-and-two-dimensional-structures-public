import Lax238815Proofs.PolyTimeIteration.Binary
import Lax238815Proofs.PolyTimeIteration.Pieces
import Lax238815Proofs.PolyTimeIteration.Zip

/-!
# Bounded iteration for polynomial-time computable functions on words

Functions on words computable in polynomial time, in the sense of
`Lax238815.PolynomialTime.PolyTime`, are closed under *bounded iteration*: a function
computable in polynomial time may be applied polynomially often, as long as all intermediate
words stay polynomially long. Without the bound on the lengths this is false, since repeated
doubling gives words of exponential length. This file collects the loops and what follows
from them; the proofs are in the files of the folder `PolyTimeIteration`.

## The loops (`PolyTimeIteration/Fold.lean`)

* `polyTime_iterate`, `polyTime_iterate_from`: `w ↦ step^[count w] (init w)`, where the number
  of rounds is the length of a word computable in polynomial time.
* `polyTime_foldl`, `polyTime_foldl_param`: a fold over a counter word, with one step for
  every letter of a finite alphabet; the steps may read a parameter word.
  `polyTime_step_of_tagged` compares two ways to state that the steps are computable in
  polynomial time, and `length_foldl_le_add_mul` bounds the accumulators of a fold whose
  steps add at most a fixed number of letters.
* `polyTime_while`: repeat a step while the first letter of the current word satisfies a test.
* `polyTime_mapAccum`: read a word letter by letter with a state that is itself a word, and
  write a word at every letter (`mapAccum`, described by `MapAccum.mapAccum_nil`,
  `MapAccum.mapAccum_cons` and `MapAccum.mapAccum_append`); `polyTime_mapAccum_tagged` writes
  the last state as well.
* `polyTime_flatMap_of_polyTime`: replace every letter of a word by the value of a function at
  a parameter word; no bound is needed here.
* Without a loop: the tests `polyTime_any` and `polyTime_all`, functions of the first letter
  (`polyTime_ofHead`, and `polyTime_headTest` for a test), and a definition by finitely many
  cases (`polyTime_cases`).

All of them rest on one machine, the loop machine of `PolyTimeIteration/LoopMachine.lean` and
`PolyTimeIteration/DoWhile.lean` (`polyTime_doWhile_reverse`), which runs a given machine
again and again and moves its output back to its input stack between two rounds.

## What follows

* Values longer than linear (`PolyTimeIteration/Padding.lean`): a word of `p(|w|)` letters
  for a polynomial `p` (`polyTime_replicate_eval`, `polyTime_replicate_eval_unit`,
  `polyTime_replicate_eval_comp`, `polyTime_append_replicate_eval`), a word repeated once for
  every letter of another (`polyTime_flatMap_const`, `polyTime_flatMap_const_self`), and all
  pairs of letters (`polyTime_product`, `polyTime_pairs`).
* Two words side by side (`PolyTimeIteration/Zip.lean`): the padded zip `zipPad` and
  `polyTime_zipPad`, `polyTime_zipWith`, `polyTime_zip`, `polyTime_take_length`,
  `polyTime_drop_length`, `polyTime_padTo`, and the tests `polyTime_decide_eq`,
  `polyTime_decide_prefix`, `polyTime_decide_length_le`, `polyTime_decide_length_lt`,
  `polyTime_decide_length_eq`, `polyTime_decide_lex_lt`. For functions of two binary words:
  `polyTime₂_decide_eq`, `polyTime₂_decide_prefix`, `polyTime₂_decide_length_le`,
  `polyTime₂_decide_lex_lt`, `polyTime₂_zipWith`, `polyTime₂_take_length`,
  `polyTime₂_drop_length`.
* Binary numbers, least significant bit first (`PolyTimeIteration/Binary.lean`): `binValue`;
  the successor (`binSucc`, `binSucc_bits`, `polyTime_binSucc`); unary to binary
  (`polyTime_bits_length`, `polyTime_bits_length_comp`).
* Pieces and blocks (`PolyTimeIteration/Pieces.lean`): `polyTime_takeWhile`,
  `polyTime_dropWhile`, `polyTime_dropLast`; the parts before and after the first separator
  (`beforeSep`, `afterSep`, `polyTime_beforeSep`, `polyTime_afterSep`);
  `polyTime_flatMap_splitOnP`, `polyTime_flatMap_splitOn` and `polyTime_intercalate_splitOn`
  (apply a function to every piece between separators); block coding (`blocksOfWidth`,
  `blocksOfWidth_flatten`, `polyTime_flatMap_blocksOfWidth`,
  `polyTime_flatMap_blocksOfWidth_vector`).
* Examples, in this file: `polyTime_decide_palindrome`, `polyTime_replicate_length_mul`,
  `polyTime_bits_length_add`, `polyTime₂_iterate`.

## How to prove that a new function is computable in polynomial time

1. Write the function as a composition of functions already known to be computable in
   polynomial time and close the goal by `polyTime_of_eq (polyTime_comp … …) fun w => by simp`.
   The statement `PolyTime f` asks for `f` itself, so the last step is always an equation
   between the composition and `f`.
2. One pass from left to right with a finite memory is a sequential transducer:
   `polyTime_transduce`, with `transduce_cons`, `transduce_nil` and `transduce_of_absorbing`
   for the equation. Letter-to-word maps and filters are `polyTime_flatMap`,
   `polyTime_filterMap`.
3. Two values of the same input: `polyTime_append` for their concatenation,
   `polyTime_tagged` for both in letters of two kinds (`lefts` and `rights` recover them),
   `polyTime_zipPad` and its consequences to read them in step.
4. A case distinction: `polyTime_cond` on a test that answers `[true]` or `[false]`, or
   `polyTime_cases` for finitely many cases. Tests are built with `polyTime_decide_eq`,
   `polyTime_decide_prefix`, `polyTime_decide_length_le`, `polyTime_any`, `polyTime_all`,
   `polyTime_headTest`. A function of the first letter alone is `polyTime_ofHead`.
5. A loop with a known number of rounds: find a word `ctr w` with one letter per round, and
   use `polyTime_foldl` (the step depends on the letter), `polyTime_iterate_from` (it does
   not), or `polyTime_mapAccum` (a state and an output). The hypothesis `hlen` asks for a
   polynomial bound on the accumulators after every prefix of the counter; prove it from an
   explicit description of these accumulators, or from `length_foldl_le_add_mul` if every
   step adds at most a fixed number of letters.
6. A loop that stops on a condition: `polyTime_while`, with the number of rounds and all
   lengths bounded by a polynomial.
7. A function of two binary words: state it as `PolyTime₂ F`, which unfolds to a statement
   about `pairFst` and `pairSnd`, and apply the general lemma to `polyTime_pairFst` and
   `polyTime_pairSnd`, as in `polyTime₂_decide_eq`.

The examples below follow this recipe.
-/

namespace Lax238815Proofs.PolyTimeIteration

open Polynomial
open Lax238815.PolynomialTime
open Lax238815Proofs.PolyTimeBasics Lax238815Proofs.PolyTimeClosure

variable {Γ Θ Ξ Δ : Type}

/-- The test whether a word over a finite alphabet is a palindrome, with its answer written as
a one-letter word, is computable in polynomial time. -/
theorem polyTime_decide_palindrome [Fintype Γ] [DecidableEq Γ] :
    PolyTime (fun w : List Γ => [decide (w = w.reverse)]) :=
  polyTime_decide_eq polyTime_id polyTime_reverse

/-- The product of the lengths of the values of two functions computable in polynomial time,
written in unary, is computable in polynomial time. -/
theorem polyTime_replicate_length_mul [Fintype Θ] [Fintype Ξ] {f : List Γ → List Θ}
    (hf : PolyTime f) {g : List Γ → List Ξ} (hg : PolyTime g) (a : Δ) :
    PolyTime (fun w => List.replicate ((f w).length * (g w).length) a) := by
  have hunit : PolyTime (fun w => List.replicate (g w).length ()) :=
    polyTime_of_eq (polyTime_comp hg (polyTime_map fun _ => ())) fun w => by simp
  refine polyTime_of_eq
    (polyTime_comp (polyTime_flatMap_const hf hunit) (polyTime_map fun _ => a)) fun w => ?_
  simp [flatMap_replicate]

/-- The word of the bits of the sum of the lengths of the values of two functions computable
in polynomial time is computable in polynomial time. -/
theorem polyTime_bits_length_add [Fintype Θ] [Fintype Ξ] {f : List Γ → List Θ}
    (hf : PolyTime f) {g : List Γ → List Ξ} (hg : PolyTime g) :
    PolyTime (fun w => Nat.bits ((f w).length + (g w).length)) := by
  have hf' : PolyTime (fun w => (f w).map (fun _ => ())) := polyTime_comp hf (polyTime_map _)
  have hg' : PolyTime (fun w => (g w).map (fun _ => ())) := polyTime_comp hg (polyTime_map _)
  exact polyTime_of_eq (polyTime_bits_length_comp (polyTime_append hf' hg')) fun w => by simp

/-- Bounded iteration for functions of two binary words: if `step` is computable in
polynomial time and the iterates `step^[i] x` for `i ≤ |y|` have length at most
`q(|x| + |y|)` for a polynomial `q`, then `(x, y) ↦ step^[|y|] x` is a function of two binary
words computable in polynomial time. -/
theorem polyTime₂_iterate {step : List Bool → List Bool} (hstep : PolyTime step)
    {q : Polynomial ℕ}
    (hbound : ∀ x y : List Bool, ∀ i ≤ y.length,
      (step^[i] x).length ≤ q.eval (x.length + y.length)) :
    PolyTime₂ (fun x y => step^[y.length] x) := by
  obtain ⟨p₁, hp₁⟩ := polyTime_length_le polyTime_pairFst
  obtain ⟨p₂, hp₂⟩ := polyTime_length_le polyTime_pairSnd
  refine polyTime_iterate_from hstep polyTime_pairSnd polyTime_pairFst (q := q.comp (p₁ + p₂))
    fun z i hi => ?_
  refine (hbound _ _ i hi).trans ?_
  rw [eval_comp, eval_add]
  exact Lax434930Proofs.PolynomialComposition.eval_mono q (Nat.add_le_add (hp₁ z) (hp₂ z))

end Lax238815Proofs.PolyTimeIteration
