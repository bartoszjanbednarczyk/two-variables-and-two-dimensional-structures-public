import Mathlib.Data.Set.Insert
import Mathlib.Logic.Function.Basic

/-!
---
title: Alternating Turing machines
type: definition
---
Recall that the alternating Turing machine $\mathcal{M}$ has a single tape,
which initially holds the input, and works in time $2^{n^k}$ for some
$k \geq 1$, that is, all its computation paths on inputs of length $n$ have at
most that many steps. In every step, its head moves by one cell. Let
$u = u_0 \cdots u_{n-1}$ be an input. The states of $\mathcal{M}$ are
existential, universal, accepting, or rejecting; the latter two are *halting*.
A configuration is *accepting* if its state is accepting, or existential and
some successor configuration is accepting, or universal and all successor
configurations are accepting; $\mathcal{M}$ *accepts* $u$ if its initial
configuration on $u$ is accepting. Following Kieroński, we assume without loss
of generality that $q_0$ is the initial and $q_{\mathrm{rej}}$ the only
rejecting state, that every non-halting configuration has exactly two
successor configurations, and that the head never moves left of its initial
position. We describe configurations in the standard way, by unary predicates
$\mathrm{A}_a$ for letters $a$, $\mathrm{Q}_q$ for states $q$, and
$\mathrm{H}$, which form $\sigma_{\mathrm{aux}}$: every cell carries the
predicate of its letter, and the cell under the head also carries $\mathrm{H}$
and the predicate of the state. The blank letter is $\sqcup$. A transition
$t = (q', a', d)$ writes $a'$, enters $q'$, and moves the head by
$d \in \{-1, +1\}$; we write $t(c)$ for the configuration obtained from $c$ by
applying $t$. For every non-halting state $q$ and letter $a$, we fix an order
$t^1_{q,a}, t^2_{q,a}$ of the two transitions applicable in $q$ reading $a$.

Working in time is defined for any bound $f(n)$ in place of $2^{n^k}$. The
predicates $\mathrm{A}_a$, $\mathrm{Q}_q$ and $\mathrm{H}$ of
$\sigma_{\mathrm{aux}}$ are defined with the sentence that encodes runs; the
blank letter is part of the machine. States and letters are numbered. The tape
is infinite in both directions, the input is a word over the tape alphabet,
written from cell $0$ on, and the head starts on cell $0$. The time bound, and
for normalised machines the condition on the head, are for all these words, the
blank and the letters used only for work included. A halting configuration has no
successor, and the accepting configurations are the least set closed under the
three clauses. A non-halting configuration without a successor, which a
normalised machine does not have, is accepting if it is universal, and not if it
is existential. The assumptions made following Kieroński are a property of
machines here, which we call *normalised*, with the state $q_{\mathrm{rej}}$ and
the order of the transitions as parameters; that they can be assumed is a
statement of its own. Exactly two successor configurations is read as exactly two
distinct applicable transitions, for every non-halting state and every letter.
-/

namespace Lax238815.Machines

/-- The four kinds of states. -/
inductive StateKind
  | existential
  | universal
  | accepting
  | rejecting

/-- The two directions in which the head moves: by `-1` and by `+1`. -/
inductive Dir
  | left
  | right

/-- An alternating Turing machine with a single tape. -/
structure ATM where
  /-- The number of states. -/
  numStates : ℕ
  /-- The number of tape letters. -/
  numLetters : ℕ
  /-- The kind of every state. -/
  kind : Fin numStates → StateKind
  /-- The initial state `q₀`. -/
  init : Fin numStates
  /-- The blank letter. -/
  blank : Fin numLetters
  /-- The transitions `(q', a', d)` applicable in a state reading a letter. -/
  δ : Fin numStates → Fin numLetters → Set (Fin numStates × Fin numLetters × Dir)

namespace ATM

variable (M : ATM)

/-- The states of the machine. -/
abbrev State : Type := Fin M.numStates

/-- The tape letters of the machine. -/
abbrev Letter : Type := Fin M.numLetters

/-- A transition `(q', a', d)`: write `a'`, enter `q'`, move the head by
`d`. -/
abbrev Transition : Type := M.State × M.Letter × Dir

/-- A state is halting if it is accepting or rejecting. -/
def Halting (q : M.State) : Prop :=
  M.kind q = .accepting ∨ M.kind q = .rejecting

/-- A configuration: the state, the position of the head, and the content of
the tape. -/
structure Config where
  /-- The state. -/
  state : M.State
  /-- The cell under the head. -/
  head : ℤ
  /-- The letter in every cell. -/
  tape : ℤ → M.Letter

variable {M}

/-- The letter under the head. -/
def Config.scanned (c : M.Config) : M.Letter := c.tape c.head

/-- `t(c)`: the configuration obtained from `c` by applying the transition
`t = (q', a', d)`. -/
def Config.apply (c : M.Config) (t : M.Transition) : M.Config where
  state := t.1
  head :=
    match t.2.2 with
    | .left => c.head - 1
    | .right => c.head + 1
  tape := Function.update c.tape c.head t.2.1

variable (M)

/-- The initial configuration on the input `u`: the state `q₀`, the head on
cell `0`, the input on the cells `0, …, |u| - 1`, and blanks elsewhere. -/
def initial (u : List M.Letter) : M.Config where
  state := M.init
  head := 0
  tape := fun i => if 0 ≤ i then u.getD i.toNat M.blank else M.blank

/-- `c'` is a successor configuration of `c`: the state of `c` is not halting,
and `c'` arises by a transition applicable in `c`. -/
def Step (c c' : M.Config) : Prop :=
  ¬ M.Halting c.state ∧ ∃ t ∈ M.δ c.state c.scanned, c' = c.apply t

/-- `M.ReachIn j c c'`: some computation path leads from `c` to `c'` in
exactly `j` steps. -/
inductive ReachIn : ℕ → M.Config → M.Config → Prop
  | zero (c : M.Config) : ReachIn 0 c c
  | succ {j : ℕ} {c c' c'' : M.Config} : ReachIn j c c' → M.Step c' c'' → ReachIn (j + 1) c c''

/-- The machine works in time `f`: all its computation paths on inputs of
length `n` have at most `f n` steps. -/
def WorksInTime (f : ℕ → ℕ) : Prop :=
  ∀ (u : List M.Letter) (j : ℕ) (c : M.Config), M.ReachIn j (M.initial u) c → j ≤ f u.length

/-- The accepting configurations. -/
inductive Accepting : M.Config → Prop
  | accepting (c : M.Config) : M.kind c.state = .accepting → Accepting c
  | existential (c c' : M.Config) :
      M.kind c.state = .existential → M.Step c c' → Accepting c' → Accepting c
  | universal (c : M.Config) :
      M.kind c.state = .universal → (∀ c', M.Step c c' → Accepting c') → Accepting c

/-- The machine accepts `u` if its initial configuration on `u` is
accepting. -/
def Accepts (u : List M.Letter) : Prop := M.Accepting (M.initial u)

/-- The machine is normalised, with rejecting state `rej` and with the order
`t₁ q a`, `t₂ q a` of the two transitions applicable in `q` reading `a`: `rej`
is the only rejecting state, every non-halting configuration has exactly two
successor configurations, and the head never moves left of its initial
position. -/
structure Normal (t₁ t₂ : M.State → M.Letter → M.Transition) (rej : M.State) : Prop where
  /-- `rej` is the only rejecting state. -/
  rej_only : ∀ q, M.kind q = .rejecting ↔ q = rej
  /-- In a non-halting state exactly two transitions are applicable. -/
  two : ∀ q a, ¬ M.Halting q → M.δ q a = {t₁ q a, t₂ q a} ∧ t₁ q a ≠ t₂ q a
  /-- The head never moves left of its initial position. -/
  head_nonneg : ∀ (u : List M.Letter) (j : ℕ) (c : M.Config),
    M.ReachIn j (M.initial u) c → 0 ≤ c.head

end ATM

end Lax238815.Machines
