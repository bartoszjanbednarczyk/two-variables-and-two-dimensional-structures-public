import Lax238815Proofs.CodeFacts
import Lax238815Proofs.PolyTimeClosure
import Lax238815Proofs.PolyTimeIteration
import Lax238815Proofs.StepsOnTokens

/-!
# Recognising the codes of good formulas in polynomial time

The stack machine of `Lax238815Proofs.CodeFacts.Machine` reads the tokens of a formula from
left to right with a stack of obligations, and it accepts exactly the tokens of the formulas
that are good for its options (`CodeFacts.run_eq_some_nil_iff`). This module runs the machine
on words, so that the test whether it accepts the tokens of a word is computable in polynomial
time (`polyTime_stk`).

A state of the machine is written as a word over the obligations and a blank: the stack, or
one blank after a failure (`stkEnc`, `stkEnc_eq_nil`). One step of the machine becomes a
function on these words (`stkStep`) that follows the step of the machine (`stkStep_enc`,
`foldl_stkStep`), and the fold of the steps ends with the empty word exactly on the tokens of
a good formula (`foldl_stkStep_eq_nil_iff`). A sequential transducer computes one step
(`transduce_stk`), so it is computable in polynomial time (`polyTime_stkStep`), and it adds at
most two letters to the word (`length_stkStep`). Hence the fold of the steps over a list of
tokens is computable in polynomial time (`polyTime_foldl_stkStep`), and so is the fold over the
tokens of a word, split into tokens of five bits by `Lax238815Proofs.StepsOnTokens.dec`. On
these tokens, a word is the code of a good formula exactly if the machine accepts them and
they write the word back (`mem_problem_good_iff_dec`).

The state of the pass `CodeFacts.ordScan` over the distinguished symbols is written as a word
in the same way (`encOrdState`), and the answer is read off its first letter (`ordOk`,
`ordOk_encOrdState`). One step of the pass on these words (`ordStepW`) is built from the pieces
`ordReset` and `ordDigit` and takes as a parameter the test `good` that gives the answer at a
stop token. If `good` gives on the word of each state the answer of the pass with a table
`tbl`, then the fold of these steps follows the pass with `tbl` (`encOrdState_step`,
`encOrdState_scan`). A step adds at most one letter (`length_ordStepW_le`), so if `good` is
computable in polynomial time, then so is the fold over a list of tokens (`polyTime_ordStepW`,
`polyTime_ordRunT`).
-/

namespace Lax238815Proofs.CodeRecogniser

open Lax434930.PolynomialTime
open Lax238815.Syntax Lax238815.SentenceCodes Lax238815.PolynomialTime
open Lax238815Proofs.CodeFacts Lax238815Proofs.PolyTimeBasics Lax238815Proofs.PolyTimeClosure
open Lax238815Proofs.PolyTimeIteration
open Lax238815Proofs.StepsOnTokens (dec pt_dec tokFintype)

attribute [local instance] tokFintype

/-! ### The stack machine on words -/

/-- The machine puts at most three obligations in place of one. -/
theorem act_length (p : Opts) (o : Obl) (a : Token) (l : List Obl)
    (h : act p o a = some l) : l.length ≤ 3 := by
  cases o <;> cases a <;> simp only [act] at h <;>
    (try split_ifs at h) <;> (try cases h) <;> simp

/-- The state of the stack machine as a word: the stack, or one blank after a failure. -/
def stkEnc : Option (List Obl) → List (Option Obl)
  | none => [none]
  | some l => l.map some

/-- One step of the stack machine on words. -/
def stkStep (p : Opts) (a : Token) : List (Option Obl) → List (Option Obl)
  | some o :: r =>
    match act p o a with
    | some l => l.map some ++ r
    | none => [none]
  | _ => [none]

/-- One step on words follows one step of the machine. -/
theorem stkStep_enc (p : Opts) (a : Token) (s : Option (List Obl)) :
    stkStep p a (stkEnc s) = stkEnc (step p s a) := by
  rcases s with _ | _ | ⟨o, r⟩
  · rfl
  · rfl
  · simp only [stkEnc, List.map_cons, stkStep, step, Option.bind_some]
    cases act p o a <;> simp

/-- The run on words follows the run of the machine. -/
theorem foldl_stkStep (p : Opts) (ts : List Token) (s : Option (List Obl)) :
    ts.foldl (fun acc a => stkStep p a acc) (stkEnc s) = stkEnc (run p s ts) := by
  induction ts generalizing s with
  | nil => rfl
  | cons a ts ih =>
    rw [List.foldl_cons, stkStep_enc, ih]
    rfl

/-- The word of a state is empty exactly for the empty stack. -/
theorem stkEnc_eq_nil (s : Option (List Obl)) : stkEnc s = [] ↔ s = some [] := by
  rcases s with _ | l
  · simp [stkEnc]
  · simp [stkEnc]

/-- The stack machine accepts a list of tokens exactly if they are the tokens of a good
formula. -/
theorem foldl_stkStep_eq_nil_iff (p : Opts) (b : Bnd) (ts : List Token) :
    ts.foldl (fun acc t => stkStep p t acc) [some (Obl.form b)] = [] ↔
      ∃ φ, Good p b φ ∧ ts = tokens φ := by
  rw [show ([some (Obl.form b)] : List (Option Obl)) = stkEnc (some [Obl.form b]) from rfl,
    foldl_stkStep, stkEnc_eq_nil, run_eq_some_nil_iff]

/-- A word is the code of a good formula exactly if the stack machine accepts the tokens `dec`
of its blocks of five bits and these tokens write the word back. -/
theorem mem_problem_good_iff_dec {p : Opts} {b : Bnd} {w : Word} :
    w ∈ problem {φ | Good p b φ} ↔
      run p (some [Obl.form b]) (dec w) = some [] ∧ (dec w).flatMap Token.bits = w := by
  rw [← StepsOnTokens.toks_eq_dec]
  exact mem_problem_good_iff

/-- One step on words as a transducer: its state says whether the first letter has been read
and the rest is kept. -/
def stkT (p : Opts) (a : Token) : Option Bool → Option Obl → Option Bool
  | none, some o => some (act p o a).isSome
  | none, none => some false
  | some b, _ => some b

/-- What the transducer writes. -/
def stkO (p : Opts) (a : Token) : Option Bool → Option Obl → List (Option Obl)
  | none, some o =>
    match act p o a with
    | some l => l.map some
    | none => [none]
  | none, none => [none]
  | some true, x => [x]
  | some false, _ => []

/-- What the transducer writes at the end. -/
def stkF : Option Bool → List (Option Obl)
  | none => [none]
  | some _ => []

/-- Once the first letter is read and allowed, the transducer keeps the rest. -/
theorem flatMap_stkO_keep (p : Opts) (a : Token) (r : List (Option Obl)) :
    r.flatMap (stkO p a (some true)) = r := by
  induction r with
  | nil => rfl
  | cons x r ih => simp [stkO, ih]

/-- The transducer performs one step on words. -/
theorem transduce_stk (p : Opts) (a : Token) (u : List (Option Obl)) :
    transduce (stkT p a) (stkO p a) stkF none u = stkStep p a u := by
  rcases u with _ | ⟨_ | o, r⟩
  · rfl
  · rw [transduce_cons, transduce_of_absorbing _ _ _ _ (fun _ => rfl)]
    simp [stkO, stkT, stkF, stkStep]
  · rw [transduce_cons]
    cases h : act p o a with
    | none =>
      rw [transduce_of_absorbing _ _ _ _ (fun _ => rfl)]
      simp [stkO, stkT, stkF, stkStep, h]
    | some l =>
      rw [transduce_of_absorbing _ _ _ _ (fun _ => rfl)]
      simp only [stkT, h, Option.isSome_some]
      rw [flatMap_stkO_keep]
      simp [stkO, stkF, stkStep, h]

/-- One step on words is computable in polynomial time. -/
theorem polyTime_stkStep (p : Opts) (a : Token) : PolyTime (stkStep p a) :=
  polyTime_of_eq (polyTime_transduce (stkT p a) (stkO p a) stkF none) (transduce_stk p a)

/-- One step on words adds at most two letters. -/
theorem length_stkStep (p : Opts) (a : Token) (x : List (Option Obl)) :
    (stkStep p a x).length ≤ x.length + 2 := by
  rcases x with _ | ⟨_ | o, r⟩
  · simp [stkStep]
  · simp [stkStep]
  · simp only [stkStep]
    cases h : act p o a with
    | none => simp
    | some l =>
      have := act_length p o a l h
      simp
      omega

/-- The state of the stack machine after a list of tokens is computable in polynomial time. -/
theorem polyTime_foldl_stkStep (p : Opts) (b : Bnd) :
    PolyTime (fun ts : List Token =>
      ts.foldl (fun acc t => stkStep p t acc) [some (Obl.form b)]) := by
  refine polyTime_foldl (polyTime_stkStep p) polyTime_id
    (polyTime_const [some (Obl.form b)]) (q := Polynomial.C 1 + Polynomial.C 2 * Polynomial.X)
    fun w k _ => ?_
  have h₁ := length_foldl_le_add_mul (length_stkStep p) ((id w).take k)
    [some (Obl.form b)]
  have h₂ : ((id w).take k).length ≤ w.length := by
    rw [List.length_take]
    exact Nat.min_le_right _ _
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  simp only [List.length_singleton] at h₁
  omega

/-- The test whether the stack machine accepts the tokens of a word is computable in
polynomial time. -/
theorem polyTime_stk (p : Opts) (b : Bnd) :
    PolyTime (fun w => [decide ((dec w).foldl (fun acc a => stkStep p a acc)
      [some (Obl.form b)] = [])]) :=
  polyTime_decide_eq (polyTime_comp pt_dec (polyTime_foldl_stkStep p b)) (polyTime_const [])

/-! ### The pass over the distinguished symbols on words

A state of the pass `CodeFacts.ordScan` is written as a word: one letter for the kind of the
symbol being read and the answer so far, then the digits read. The answer is read off the
first letter. A step on these words takes the test at a stop token as a parameter, so that
the same step serves every table of allowed symbols.
-/

/-- The letters of the state of the pass over the tokens. -/
abbrev OrdLetter : Type := (Option Bool × Bool) ⊕ Bool

/-- The state of the pass over the tokens as a word: a letter for the kind of the symbol
being read, if any, and for the answer so far, followed by the digits read. -/
def encOrdState : OrdState → List OrdLetter
  | (none, ok) => [Sum.inl (none, ok)]
  | (some (k, ds), ok) => Sum.inl (some k, ok) :: ds.map Sum.inr

/-- The answer so far, read off the first letter of the state. -/
def ordOk : Option OrdLetter → Bool
  | some (Sum.inl (_, ok)) => ok
  | _ => false

/-- The state after the token of a distinguished symbol of kind `k`; the answer so far is kept
from the first letter `h` of the state before. -/
def ordReset (k : Bool) (h : Option OrdLetter) : List OrdLetter :=
  [Sum.inl (some k, ordOk h)]

/-- The first letter of the state, followed by the digit `d` if a symbol is being read. -/
def ordDigit (d : Bool) : Option OrdLetter → List OrdLetter
  | some (Sum.inl (some k, ok)) => [Sum.inl (some k, ok), Sum.inr d]
  | some x => [x]
  | none => []

/-- The answer of the pass is read off the first letter of its state. -/
theorem ordOk_encOrdState (s : OrdState) :
    ordOk (encOrdState s).head? = s.2 := by
  rcases s with ⟨_ | ⟨k, ds⟩, ok⟩ <;> rfl

/-- One step of the pass over the tokens, on states written as words; at a stop token the
answer so far becomes the value of `good` on the state. -/
def ordStepW (good : List OrdLetter → Bool) : Token → List OrdLetter → List OrdLetter
  | .le, acc => ordReset false acc.head?
  | .succ, acc => ordReset true acc.head?
  | .zero, acc => ordDigit false acc.head? ++ acc.tail
  | .one, acc => ordDigit true acc.head? ++ acc.tail
  | .stop, acc => [Sum.inl (none, good acc)]
  | _, acc => acc

/-- If `good` gives on the word of each state the answer of the pass with the table `tbl` at a
stop token, then a step of the pass on words is a step of the pass. -/
theorem encOrdState_step {tbl : Bool × List Bool → Bool} {good : List OrdLetter → Bool}
    (hgood : ∀ s : OrdState, good (encOrdState s) = (s.2 && (match s.1 with
      | none => true
      | some x => tbl x)))
    (s : OrdState) (t : Token) :
    encOrdState (ordStep tbl s t) = ordStepW good t (encOrdState s) := by
  cases t
  case stop =>
    rw [ordStepW, hgood]
    rfl
  all_goals rcases s with ⟨_ | ⟨k, ds⟩, ok⟩ <;> rfl

/-- If `good` gives on the word of each state the answer of the pass with the table `tbl` at a
stop token, then a run of the pass on words is a run of the pass. -/
theorem encOrdState_scan {tbl : Bool × List Bool → Bool} {good : List OrdLetter → Bool}
    (hgood : ∀ s : OrdState, good (encOrdState s) = (s.2 && (match s.1 with
      | none => true
      | some x => tbl x)))
    (s : OrdState) (ts : List Token) :
    encOrdState (ordScan tbl s ts) =
      ts.foldl (fun acc t => ordStepW good t acc) (encOrdState s) := by
  induction ts generalizing s with
  | nil => rfl
  | cons t ts ih =>
    rw [List.foldl_cons, ← encOrdState_step hgood, ← ih]
    rfl

/-- A step of the pass makes the state at most one letter longer. -/
theorem length_ordStepW_le (good : List OrdLetter → Bool) (t : Token) (acc : List OrdLetter) :
    (ordStepW good t acc).length ≤ acc.length + 1 := by
  cases t <;> simp only [ordStepW, ordReset, List.length_singleton, List.length_append]
  all_goals first
    | omega
    | (rcases acc with _ | ⟨⟨_ | k, ok⟩ | d, r⟩ <;> simp [ordDigit] <;> omega)

/-- If `good` is computable in polynomial time, then so is a step of the pass on words. -/
theorem polyTime_ordStepW {good : List OrdLetter → Bool}
    (hgood : PolyTime (fun acc : List OrdLetter => [good acc])) (t : Token) :
    PolyTime (ordStepW good t) := by
  cases t
  case le => exact polyTime_ofHead (ordReset false)
  case succ => exact polyTime_ofHead (ordReset true)
  case zero => exact polyTime_append (polyTime_ofHead (ordDigit false)) polyTime_tail
  case one => exact polyTime_append (polyTime_ofHead (ordDigit true)) polyTime_tail
  case stop =>
    exact polyTime_of_eq (polyTime_comp hgood (polyTime_map fun b => Sum.inl (none, b)))
      fun acc => rfl
  all_goals exact polyTime_id

/-- If `good` is computable in polynomial time, then so is the state of the pass on words after
a list of tokens, from the word of the initial state `(none, true)`. -/
theorem polyTime_ordRunT {good : List OrdLetter → Bool}
    (hgood : PolyTime (fun acc : List OrdLetter => [good acc])) :
    PolyTime (fun ts : List Token =>
      ts.foldl (fun acc t => ordStepW good t acc) (encOrdState (none, true))) := by
  refine polyTime_foldl (polyTime_ordStepW hgood) polyTime_id
    (polyTime_const (encOrdState (none, true))) (q := Polynomial.C 1 + Polynomial.X)
    fun w k _ => ?_
  have h₁ := length_foldl_le_add_mul (length_ordStepW_le good) ((id w).take k)
    (encOrdState (none, true))
  have h₂ : ((id w).take k).length ≤ w.length := by
    rw [List.length_take]
    exact Nat.min_le_right _ _
  have h₄ : (encOrdState (none, true)).length = 1 := rfl
  simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
  omega

end Lax238815Proofs.CodeRecogniser
