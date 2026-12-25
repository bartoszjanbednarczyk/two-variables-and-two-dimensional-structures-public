import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Lax238815Proofs.CodeFacts.Readability

/-!
# A stack machine that reads formulas in prefix notation

The tokens of a formula are read from left to right with a stack of *obligations*: what
the remaining tokens must still consist of. At the beginning one formula is expected. Every
token discharges the obligation on the top of the stack and may put new ones in its place:
after the token of a conjunction two formulas are expected, after the token of a predicate
a number and a list of terms closed by the stop token, and so on. A list of tokens is
accepted if the stack is empty exactly at its end.

An obligation for a formula or a term records which of the two variables are bound at this
place, an obligation for a list of terms how many terms were read, and an obligation for a
number whether its last digit read was a zero, so that the machine can check that no
variable occurs free, that the number of arguments of a predicate is admitted, and that no
number ends with the digit zero: numbers are written with the least significant digit
first, so such a zero would be a superfluous leading zero, which the tokens of a number
never have. The options tell whether counting quantifiers, constants, predicates of any
arity and predicates with two arguments are admitted.

The machine accepts a list of tokens exactly if it consists of the tokens of a formula that
is *good* for the options and the set of variables bound at the beginning.
-/

namespace Lax238815Proofs.CodeFacts

open Lax434930.PolynomialTime Lax238815.Syntax Lax238815.SentenceCodes

/-- A set of bound variables: whether `x` is bound and whether `y` is bound. -/
abbrev Bnd := Bool × Bool

/-- Whether a variable is bound. -/
def Bnd.has (b : Bnd) : Var → Bool
  | .x => b.1
  | .y => b.2

/-- The set of bound variables after a variable was bound. -/
def Bnd.add (b : Bnd) : Var → Bnd
  | .x => (true, b.2)
  | .y => (b.1, true)

/-- The options of the machine. -/
structure Opts where
  /-- Counting quantifiers are admitted. -/
  cnt : Bool
  /-- Constants are admitted. -/
  cst : Bool
  /-- Predicates of any arity are admitted. -/
  ar : Bool
  /-- Predicates with two arguments are admitted. Those with one argument always are. -/
  two : Bool

/-- An obligation: what a part of the remaining tokens must consist of. -/
inductive Obl
  /-- A formula whose free variables are bound. -/
  | form (b : Bnd)
  /-- A variable and a formula whose free variables are bound or that variable. -/
  | quant (b : Bnd)
  /-- A term that is a constant or a bound variable. -/
  | term (b : Bnd)
  /-- Terms and the stop token, after `k` terms of the list (three stands for three or more). -/
  | args (b : Bnd) (k : Fin 4)
  /-- The remaining digits of a number that may end here, and the stop token. -/
  | num
  /-- The remaining digits of a number whose last digit read was a zero, and the stop
  token. -/
  | numZ
  deriving DecidableEq, Fintype

/-- The number of terms read after one more term, where three stands for three or more. -/
def bump (k : Fin 4) : Fin 4 := if k = 0 then 1 else if k = 1 then 2 else 3

/-- For `m ≤ 2`: the counter after one more term, with `n` terms still to come, counts `m`
terms in all exactly if the counter before it, with `n + 1` terms to come, does. -/
theorem bump_spec (k : Fin 4) (n m : ℕ) (hm : m ≤ 2) :
    (bump k).val + n = m ↔ k.val + (n + 1) = m := by
  fin_cases k <;> simp [bump] <;> omega

/-- The number of terms of a list is admitted: it is one, or two if predicates with two
arguments are admitted, unless predicates of any arity are. -/
def ArityOk (p : Opts) (n : ℕ) : Prop := p.ar = true ∨ n = 1 ∨ (p.two = true ∧ n = 2)

/-- Whether a number of terms is admitted can be computed. -/
instance ArityOk.decidable (p : Opts) (n : ℕ) : Decidable (ArityOk p n) := by
  unfold ArityOk
  infer_instance

/-- With one more term read, the number of terms is admitted exactly if it was before. -/
theorem arityOk_bump (p : Opts) (k : Fin 4) (n : ℕ) :
    ArityOk p ((bump k).val + n) ↔ ArityOk p (k.val + (n + 1)) := by
  unfold ArityOk
  rw [bump_spec k n 1 (by omega), bump_spec k n 2 (by omega)]

/-- The action of the machine: the obligations that replace the obligation on the top of
the stack when a token is read, if the token is admitted there. -/
def act (p : Opts) : Obl → Token → Option (List Obl)
  | .form _, .verum => some []
  | .form b, .neg => some [.form b]
  | .form b, .and => some [.form b, .form b]
  | .form b, .or => some [.form b, .form b]
  | .form b, .ex => some [.quant b]
  | .form b, .all => some [.quant b]
  | .form b, .exGe => if p.cnt then some [.num, .quant b] else none
  | .form b, .eq => some [.term b, .term b]
  | .form b, .le => some [.num, .term b, .term b]
  | .form b, .succ => some [.num, .term b, .term b]
  | .form b, .rel => some [.num, .args b 0]
  | .quant b, .x => some [.form (b.add .x)]
  | .quant b, .y => some [.form (b.add .y)]
  | .term b, .x => if b.has .x then some [] else none
  | .term b, .y => if b.has .y then some [] else none
  | .term _, .const => if p.cst then some [.num] else none
  | .args b k, .x => if b.has .x then some [.args b (bump k)] else none
  | .args b k, .y => if b.has .y then some [.args b (bump k)] else none
  | .args b k, .const => if p.cst then some [.num, .args b (bump k)] else none
  | .args _ k, .stop => if ArityOk p k.val then some [] else none
  | .num, .zero => some [.numZ]
  | .num, .one => some [.num]
  | .num, .stop => some []
  | .numZ, .zero => some [.numZ]
  | .numZ, .one => some [.num]
  | _, _ => none

/-- One step of the machine. The state is the stack of obligations, or nothing after a
token that was not admitted. -/
def step (p : Opts) (s : Option (List Obl)) (t : Token) : Option (List Obl) :=
  s.bind fun st =>
    match st with
    | [] => none
    | o :: r => (act p o t).map (· ++ r)

/-- The state of the machine after a list of tokens. -/
def run (p : Opts) (s : Option (List Obl)) (ts : List Token) : Option (List Obl) :=
  ts.foldl (step p) s

/-- A term is good: it is a bound variable, or a constant if constants are admitted. -/
def GoodTerm (p : Opts) (b : Bnd) : Term ℕ → Prop
  | .var v => b.has v = true
  | .const _ => p.cst = true

/-- An atom is good: its terms are good, and if it is a predicate applied to terms, their
number is admitted. -/
def GoodAtom (p : Opts) (b : Bnd) : Atom ℕ ℕ → Prop
  | .eq s t => GoodTerm p b s ∧ GoodTerm p b t
  | .ord _ s t => GoodTerm p b s ∧ GoodTerm p b t
  | .rel _ ts => (∀ t ∈ ts, GoodTerm p b t) ∧ ArityOk p ts.length

/-- A formula is good for the options and a set of bound variables: its free variables are
bound, and it has counting quantifiers, constants and predicates with other than one
argument only if the options allow them. -/
def Good (p : Opts) : Bnd → Formula ℕ ℕ → Prop
  | _, .verum => True
  | b, .atom a => GoodAtom p b a
  | b, .neg φ => Good p b φ
  | b, .and φ ψ => Good p b φ ∧ Good p b ψ
  | b, .or φ ψ => Good p b φ ∧ Good p b ψ
  | b, .ex v φ => Good p (b.add v) φ
  | b, .all v φ => Good p (b.add v) φ
  | b, .exGe _ v φ => p.cnt = true ∧ Good p (b.add v) φ

/-- A list of tokens fulfils an obligation. -/
def Sat (p : Opts) : Obl → List Token → Prop
  | .form b, u => ∃ φ, Good p b φ ∧ u = tokens φ
  | .quant b, u => ∃ v φ, Good p (b.add v) φ ∧ u = varToken v :: tokens φ
  | .term b, u => ∃ t, GoodTerm p b t ∧ u = termTokens t
  | .args b k, u => ∃ ts : List (Term ℕ), (∀ t ∈ ts, GoodTerm p b t) ∧
      ArityOk p (k.val + ts.length) ∧ u = ts.flatMap termTokens ++ [Token.stop]
  | .num, u => ∃ n, u = numTokens n
  | .numZ, u => ∃ n, n ≠ 0 ∧ u = numTokens n

/-- A list of tokens fulfils a stack of obligations: it splits into parts that fulfil the
obligations one after another. -/
def Match (p : Opts) : List Obl → List Token → Prop
  | [], u => u = []
  | o :: s, u => ∃ u₁ u₂, u = u₁ ++ u₂ ∧ Sat p o u₁ ∧ Match p s u₂

variable {p : Opts}

/-- Only the empty list of tokens fulfils the empty stack. -/
theorem match_nil {u : List Token} : Match p [] u ↔ u = [] := Iff.rfl

/-- A list of tokens fulfils a stack with an obligation on top exactly if it splits into a
part that fulfils the obligation and a part that fulfils the rest of the stack. -/
theorem match_cons {o : Obl} {s : List Obl} {u : List Token} :
    Match p (o :: s) u ↔ ∃ u₁ u₂, u = u₁ ++ u₂ ∧ Sat p o u₁ ∧ Match p s u₂ :=
  Iff.rfl

/-- A list of tokens fulfils a stack of one obligation exactly if it fulfils the
obligation. -/
theorem match_one {o : Obl} {u : List Token} : Match p [o] u ↔ Sat p o u := by
  constructor
  · rintro ⟨u₁, u₂, rfl, h, rfl⟩
    simpa using h
  · intro h
    exact ⟨u, [], by simp, h, rfl⟩

/-- A list of tokens fulfils a stack put on top of another exactly if it splits into a part
that fulfils the first and a part that fulfils the second. -/
theorem match_append {l s : List Obl} {u : List Token} :
    Match p (l ++ s) u ↔
      ∃ u₁ u₂, u = u₁ ++ u₂ ∧ Match p l u₁ ∧ Match p s u₂ := by
  induction l generalizing u with
  | nil =>
    constructor
    · intro h
      exact ⟨[], u, rfl, rfl, h⟩
    · rintro ⟨u₁, u₂, rfl, rfl, h⟩
      exact h
  | cons o l ih =>
    constructor
    · rintro ⟨u₁, u₂, rfl, ho, h⟩
      obtain ⟨u₃, u₄, rfl, hl, hs⟩ := ih.1 h
      exact ⟨u₁ ++ u₃, u₄, by simp, ⟨u₁, u₃, rfl, ho, hl⟩, hs⟩
    · rintro ⟨u₁, u₂, rfl, ⟨u₃, u₄, rfl, ho, hl⟩, hs⟩
      exact ⟨u₃, u₄ ++ u₂, by simp, ho, ih.2 ⟨u₄, u₂, rfl, hl, hs⟩⟩

/-- Soundness of the action: if a token is admitted on an obligation and the following
tokens fulfil the obligations that replace it, then the token and the following tokens
together fulfil the obligation. -/
theorem act_sound {o : Obl} {t : Token} {l : List Obl} {u : List Token}
    (h : act p o t = some l) (hm : Match p l u) : Sat p o (t :: u) := by
  cases o with
  | form b =>
    cases t <;> simp only [act, Option.some.injEq, reduceCtorEq, Option.ite_none_right_eq_some]
      at h
    · subst h
      exact ⟨.verum, trivial, by rw [match_nil.1 hm]; rfl⟩
    · subst h
      obtain ⟨φ, hφ, rfl⟩ := match_one.1 hm
      exact ⟨.neg φ, hφ, rfl⟩
    · subst h
      obtain ⟨u₁, u₂, rfl, ⟨φ, hφ, rfl⟩, hm₂⟩ := hm
      obtain ⟨ψ, hψ, rfl⟩ := match_one.1 hm₂
      exact ⟨.and φ ψ, ⟨hφ, hψ⟩, rfl⟩
    · subst h
      obtain ⟨u₁, u₂, rfl, ⟨φ, hφ, rfl⟩, hm₂⟩ := hm
      obtain ⟨ψ, hψ, rfl⟩ := match_one.1 hm₂
      exact ⟨.or φ ψ, ⟨hφ, hψ⟩, rfl⟩
    · subst h
      obtain ⟨v, φ, hφ, rfl⟩ := match_one.1 hm
      exact ⟨.ex v φ, hφ, rfl⟩
    · subst h
      obtain ⟨v, φ, hφ, rfl⟩ := match_one.1 hm
      exact ⟨.all v φ, hφ, rfl⟩
    · obtain ⟨hc, rfl⟩ := h
      obtain ⟨u₁, u₂, rfl, ⟨n, rfl⟩, hm₂⟩ := hm
      obtain ⟨v, φ, hφ, rfl⟩ := match_one.1 hm₂
      exact ⟨.exGe n v φ, ⟨hc, hφ⟩, rfl⟩
    · subst h
      obtain ⟨u₁, u₂, rfl, ⟨s, hs, rfl⟩, hm₂⟩ := hm
      obtain ⟨t, ht, rfl⟩ := match_one.1 hm₂
      exact ⟨.atom (.eq s t), ⟨hs, ht⟩, rfl⟩
    · subst h
      obtain ⟨u₁, u₂, rfl, ⟨n, rfl⟩, u₃, u₄, rfl, ⟨s, hs, rfl⟩, hm₂⟩ := hm
      obtain ⟨t, ht, rfl⟩ := match_one.1 hm₂
      exact ⟨.atom (.ord (.le n) s t), ⟨hs, ht⟩, rfl⟩
    · subst h
      obtain ⟨u₁, u₂, rfl, ⟨n, rfl⟩, u₃, u₄, rfl, ⟨s, hs, rfl⟩, hm₂⟩ := hm
      obtain ⟨t, ht, rfl⟩ := match_one.1 hm₂
      exact ⟨.atom (.ord (.succ n) s t), ⟨hs, ht⟩, rfl⟩
    · subst h
      obtain ⟨u₁, u₂, rfl, ⟨n, rfl⟩, hm₂⟩ := hm
      obtain ⟨ts, hts, hk, rfl⟩ := match_one.1 hm₂
      exact ⟨.atom (.rel n ts), ⟨hts, by simpa using hk⟩, rfl⟩
  | quant b =>
    cases t <;> simp only [act, Option.some.injEq, reduceCtorEq] at h
    · subst h
      obtain ⟨φ, hφ, rfl⟩ := match_one.1 hm
      exact ⟨.x, φ, hφ, rfl⟩
    · subst h
      obtain ⟨φ, hφ, rfl⟩ := match_one.1 hm
      exact ⟨.y, φ, hφ, rfl⟩
  | term b =>
    cases t <;> simp only [act, Option.some.injEq, reduceCtorEq, Option.ite_none_right_eq_some]
      at h
    · obtain ⟨hb, rfl⟩ := h
      exact ⟨.var .x, hb, by rw [match_nil.1 hm]; rfl⟩
    · obtain ⟨hb, rfl⟩ := h
      exact ⟨.var .y, hb, by rw [match_nil.1 hm]; rfl⟩
    · obtain ⟨hc, rfl⟩ := h
      obtain ⟨n, rfl⟩ := match_one.1 hm
      exact ⟨.const n, hc, rfl⟩
  | args b k =>
    cases t <;> simp only [act, Option.some.injEq, reduceCtorEq, Option.ite_none_right_eq_some]
      at h
    · obtain ⟨hb, rfl⟩ := h
      obtain ⟨ts, hts, hk, rfl⟩ := match_one.1 hm
      refine ⟨.var .x :: ts, ?_, ?_, rfl⟩
      · intro t ht
        rcases List.mem_cons.1 ht with rfl | ht
        · exact hb
        · exact hts t ht
      · exact (arityOk_bump p k _).1 hk
    · obtain ⟨hb, rfl⟩ := h
      obtain ⟨ts, hts, hk, rfl⟩ := match_one.1 hm
      refine ⟨.var .y :: ts, ?_, ?_, rfl⟩
      · intro t ht
        rcases List.mem_cons.1 ht with rfl | ht
        · exact hb
        · exact hts t ht
      · exact (arityOk_bump p k _).1 hk
    · obtain ⟨hc, rfl⟩ := h
      obtain ⟨u₁, u₂, rfl, ⟨n, rfl⟩, hm₂⟩ := hm
      obtain ⟨ts, hts, hk, rfl⟩ := match_one.1 hm₂
      refine ⟨.const n :: ts, ?_, ?_, by simp [termTokens]⟩
      · intro t ht
        rcases List.mem_cons.1 ht with rfl | ht
        · exact hc
        · exact hts t ht
      · exact (arityOk_bump p k _).1 hk
    · obtain ⟨hk, rfl⟩ := h
      exact ⟨[], by simp, hk, by rw [match_nil.1 hm]; rfl⟩
  | num =>
    cases t <;> simp only [act, Option.some.injEq, reduceCtorEq] at h
    · subst h
      obtain ⟨n, hn, rfl⟩ := match_one.1 hm
      exact ⟨Nat.bit false n, (numTokens_bit false n fun h => absurd h hn).symm⟩
    · subst h
      obtain ⟨n, rfl⟩ := match_one.1 hm
      exact ⟨Nat.bit true n, (numTokens_bit true n fun _ => rfl).symm⟩
    · subst h
      exact ⟨0, by rw [match_nil.1 hm, numTokens_zero]⟩
  | numZ =>
    cases t <;> simp only [act, Option.some.injEq, reduceCtorEq] at h
    · subst h
      obtain ⟨n, hn, rfl⟩ := match_one.1 hm
      exact ⟨Nat.bit false n, by simp [hn],
        (numTokens_bit false n fun h => absurd h hn).symm⟩
    · subst h
      obtain ⟨n, rfl⟩ := match_one.1 hm
      exact ⟨Nat.bit true n, by simp,
        (numTokens_bit true n fun _ => rfl).symm⟩

/-- Once a token was not admitted, the machine stays without a stack. -/
theorem run_none (ts : List Token) : run p none ts = none := by
  induction ts with
  | nil => rfl
  | cons t ts ih => exact ih

/-- With the empty stack no token is admitted. -/
theorem run_nil_cons (t : Token) (ts : List Token) : run p (some []) (t :: ts) = none :=
  run_none ts

/-- Reading a token replaces the obligation on the top of the stack by those of the
action. -/
theorem run_cons (o : Obl) (r : List Obl) (t : Token) (ts : List Token) :
    run p (some (o :: r)) (t :: ts) = run p ((act p o t).map (· ++ r)) ts := rfl

/-- Reading an admitted token replaces the obligation on the top of the stack by those of
the action. -/
theorem run_cons_of_act {o : Obl} {t : Token} {l : List Obl} (h : act p o t = some l)
    (r : List Obl) (ts : List Token) :
    run p (some (o :: r)) (t :: ts) = run p (some (l ++ r)) ts := by
  rw [run_cons, h]
  rfl

/-- Soundness of the machine: if the stack is empty after a list of tokens, the list
fulfils the stack with which the machine started. -/
theorem match_of_run {s : List Obl} {ts : List Token} (h : run p (some s) ts = some []) :
    Match p s ts := by
  induction ts generalizing s with
  | nil =>
    have hs : s = [] := Option.some.inj h
    rw [hs]
    exact rfl
  | cons t ts ih =>
    cases s with
    | nil => rw [run_nil_cons] at h; exact absurd h (by simp)
    | cons o r =>
      rw [run_cons] at h
      cases hact : act p o t with
      | none => rw [hact, Option.map_none, run_none] at h; exact absurd h (by simp)
      | some l =>
        rw [hact, Option.map_some] at h
        obtain ⟨u₁, u₂, rfl, hl, hr⟩ := match_append.1 (ih h)
        exact ⟨t :: u₁, u₂, rfl, act_sound hact hl, hr⟩

/-- The machine reads the tokens of a number and discharges the obligation for a number; if
the number is not zero, also after a zero digit. -/
theorem run_num (n : ℕ) (r : List Obl) (v : List Token) :
    run p (some (.num :: r)) (numTokens n ++ v) = run p (some r) v ∧
      (n ≠ 0 → run p (some (.numZ :: r)) (numTokens n ++ v) = run p (some r) v) := by
  induction n using Nat.binaryRec' with
  | zero => exact ⟨by rw [numTokens_zero]; rfl, fun h => absurd rfl h⟩
  | bit b n hn ih =>
    rw [numTokens_bit b n hn]
    cases b with
    | true => exact ⟨ih.1, fun _ => ih.1⟩
    | false =>
      have hn' : n ≠ 0 := fun h => by simpa using hn h
      exact ⟨ih.2 hn', fun _ => ih.2 hn'⟩

/-- The machine reads the tokens of a good term and discharges the obligation for a
term. -/
theorem run_term {b : Bnd} {t : Term ℕ} (h : GoodTerm p b t) (r : List Obl) (v : List Token) :
    run p (some (.term b :: r)) (termTokens t ++ v) = run p (some r) v := by
  cases t with
  | var w =>
    have hw : b.has w = true := h
    cases w
    · exact run_cons_of_act (l := []) (by simp [act, varToken, hw]) r v
    · exact run_cons_of_act (l := []) (by simp [act, varToken, hw]) r v
  | const c =>
    have hc : p.cst = true := h
    exact (run_cons_of_act (l := [.num]) (by simp [act, hc]) r _).trans ((run_num c r v).1)

/-- The machine reads the tokens of a list of good terms and the stop token, and discharges
the obligation for a list of terms, if the number of terms is admitted. -/
theorem run_args {b : Bnd} {ts : List (Term ℕ)} (h : ∀ t ∈ ts, GoodTerm p b t) (k : Fin 4)
    (hk : ArityOk p (k.val + ts.length)) (r : List Obl) (v : List Token) :
    run p (some (.args b k :: r)) (ts.flatMap termTokens ++ Token.stop :: v) =
      run p (some r) v := by
  induction ts generalizing k with
  | nil =>
    refine run_cons_of_act (l := []) ?_ r v
    have hk' : ArityOk p k.val := hk
    simp [act, hk']
  | cons t ts ih =>
    have hts : ∀ t ∈ ts, GoodTerm p b t := fun t ht => h t (List.mem_cons_of_mem _ ht)
    have hk' : ArityOk p ((bump k).val + ts.length) := (arityOk_bump p k _).2 hk
    have ht : GoodTerm p b t := h t List.mem_cons_self
    rw [List.flatMap_cons, List.append_assoc]
    cases t with
    | var w =>
      have hw : b.has w = true := ht
      cases w
      · exact (run_cons_of_act (l := [.args b (bump k)]) (by simp [act, varToken, hw])
          r _).trans (ih hts _ hk')
      · exact (run_cons_of_act (l := [.args b (bump k)]) (by simp [act, varToken, hw])
          r _).trans (ih hts _ hk')
    | const c =>
      have hc : p.cst = true := ht
      refine (run_cons_of_act (l := [.num, .args b (bump k)]) (by simp [act, hc]) r _).trans ?_
      exact ((run_num c _ _).1).trans (ih hts _ hk')

/-- The machine reads the tokens of a good formula and discharges the obligation for a
formula. -/
theorem run_form {b : Bnd} {φ : Formula ℕ ℕ} (h : Good p b φ) (r : List Obl)
    (v : List Token) : run p (some (.form b :: r)) (tokens φ ++ v) = run p (some r) v := by
  induction φ generalizing b r v with
  | verum => rfl
  | atom a =>
    rcases a with ⟨s, t⟩ | ⟨o | i, s, t⟩ | ⟨P, ts⟩
    · have h' : GoodTerm p b s ∧ GoodTerm p b t := h
      simp only [tokens, atomTokens, List.cons_append, List.append_assoc]
      exact ((run_cons_of_act (l := [.term b, .term b]) rfl r _).trans
        (run_term h'.1 _ _)).trans (run_term h'.2 r v)
    · have h' : GoodTerm p b s ∧ GoodTerm p b t := h
      simp only [tokens, atomTokens, ordTokens, List.cons_append, List.append_assoc]
      exact (((run_cons_of_act (l := [.num, .term b, .term b]) rfl r _).trans
        (run_num _ _ _).1).trans (run_term h'.1 _ _)).trans (run_term h'.2 r v)
    · have h' : GoodTerm p b s ∧ GoodTerm p b t := h
      simp only [tokens, atomTokens, ordTokens, List.cons_append, List.append_assoc]
      exact (((run_cons_of_act (l := [.num, .term b, .term b]) rfl r _).trans
        (run_num _ _ _).1).trans (run_term h'.1 _ _)).trans (run_term h'.2 r v)
    · have h' : (∀ t ∈ ts, GoodTerm p b t) ∧ ArityOk p ts.length := h
      simp only [tokens, atomTokens, List.cons_append, List.append_assoc, List.nil_append]
      exact ((run_cons_of_act (l := [.num, .args b 0]) rfl r _).trans
        (run_num _ _ _).1).trans (run_args h'.1 0 (by simpa using h'.2) r v)
  | neg φ ih => exact (run_cons_of_act (l := [.form b]) rfl r _).trans (ih h r v)
  | and φ ψ ih₁ ih₂ =>
    have h' : Good p b φ ∧ Good p b ψ := h
    simp only [tokens, List.cons_append, List.append_assoc]
    exact ((run_cons_of_act (l := [.form b, .form b]) rfl r _).trans
      (ih₁ h'.1 _ _)).trans (ih₂ h'.2 r v)
  | or φ ψ ih₁ ih₂ =>
    have h' : Good p b φ ∧ Good p b ψ := h
    simp only [tokens, List.cons_append, List.append_assoc]
    exact ((run_cons_of_act (l := [.form b, .form b]) rfl r _).trans
      (ih₁ h'.1 _ _)).trans (ih₂ h'.2 r v)
  | ex w φ ih =>
    have h' : Good p (b.add w) φ := h
    refine (run_cons_of_act (l := [.quant b]) rfl r _).trans ?_
    cases w
    · exact (run_cons_of_act (l := [.form (b.add .x)]) rfl r _).trans (ih h' r v)
    · exact (run_cons_of_act (l := [.form (b.add .y)]) rfl r _).trans (ih h' r v)
  | all w φ ih =>
    have h' : Good p (b.add w) φ := h
    refine (run_cons_of_act (l := [.quant b]) rfl r _).trans ?_
    cases w
    · exact (run_cons_of_act (l := [.form (b.add .x)]) rfl r _).trans (ih h' r v)
    · exact (run_cons_of_act (l := [.form (b.add .y)]) rfl r _).trans (ih h' r v)
  | exGe n w φ ih =>
    have h' : p.cnt = true ∧ Good p (b.add w) φ := h
    simp only [tokens, List.cons_append, List.append_assoc]
    refine ((run_cons_of_act (l := [.num, .quant b]) (by simp [act, h'.1]) r _).trans
      (run_num _ _ _).1).trans ?_
    cases w
    · exact (run_cons_of_act (l := [.form (b.add .x)]) rfl r _).trans (ih h'.2 r v)
    · exact (run_cons_of_act (l := [.form (b.add .y)]) rfl r _).trans (ih h'.2 r v)

/-- The machine that starts with the obligation for one formula accepts a list of tokens
exactly if the list consists of the tokens of a good formula. -/
theorem run_eq_some_nil_iff {b : Bnd} {ts : List Token} :
    run p (some [.form b]) ts = some [] ↔ ∃ φ, Good p b φ ∧ ts = tokens φ := by
  constructor
  · intro h
    exact match_one.1 (match_of_run h)
  · rintro ⟨φ, hφ, rfl⟩
    have := run_form hφ [] []
    rwa [List.append_nil] at this

end Lax238815Proofs.CodeFacts
