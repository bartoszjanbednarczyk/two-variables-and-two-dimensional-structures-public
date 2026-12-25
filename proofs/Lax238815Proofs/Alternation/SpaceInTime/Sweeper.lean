import Lax238815.Machines
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic

/-!
# Sweeping machines

A *sweeping machine* works on a region of cells that lies between two blank cells of a tape.
Its head travels across the region in one direction, rewriting every cell it passes; when it
reaches the blank cell behind the last cell it turns round, and it may first add one new cell to
the region at that end. Its states are existential, universal, accepting or rejecting, as for an
alternating Turing machine.

A configuration of a sweeping machine is a state together with the cells that lie ahead of the
head (the nearest first, the first of them under the head) and the cells already passed (the
nearest first). The head is on a blank cell exactly when no cell lies ahead. The direction of
travel is not part of the configuration.

This file defines sweeping machines, their steps with the number of machine steps they cost,
their accepting configurations and their time bounds, and it turns a sweeping machine into an
alternating Turing machine with one tape whose blank letter delimits the region. The machine
accepts a word exactly when the sweeping machine accepts the region formed by the longest
blank-free prefix of the word, and its computation paths have at most `t` steps if all weighted
paths of the sweeping machine cost at most `t`.
-/

namespace Lax238815Proofs.Alternation.SpaceInTime

open Lax238815.Machines

/-- A sweeping machine: finitely many cells and states, the kind of every state, the start
state, the possible actions on a cell (a new state and a new content of the cell), and the
possible actions on the blank cell at the end of the region (a new state and, optionally, a new
cell added to the region at that end). -/
structure Sweeper where
  /-- The contents a cell of the region may have. -/
  Cell : Type
  /-- The states. -/
  State : Type
  [finCell : Fintype Cell]
  [finState : Fintype State]
  /-- The kind of every state. -/
  kind : State → StateKind
  /-- The start state. -/
  start : State
  /-- The actions on a cell: the new state and the new content of the cell. -/
  onCell : State → Cell → Set (State × Cell)
  /-- The actions at the end of the region: the new state and an optional new cell. -/
  onMark : State → Set (State × Option Cell)

attribute [instance] Sweeper.finCell Sweeper.finState

namespace Sweeper

variable (P : Sweeper)

/-- A state is halting if it is accepting or rejecting. -/
def Halting (q : P.State) : Prop :=
  P.kind q = .accepting ∨ P.kind q = .rejecting

/-- A configuration: the state, the cells already passed (nearest first), and the cells ahead
(nearest first; the head is on the first of them, or on the blank cell if there is none). -/
structure Cfg where
  /-- The state. -/
  state : P.State
  /-- The cells already passed in this sweep, the nearest first. -/
  behind : List P.Cell
  /-- The cells ahead in this sweep, the nearest first. -/
  ahead : List P.Cell

/-- `P.Step n c c'`: the configuration `c'` arises from `c` by one action, which costs `n`
steps of the Turing machine: rewriting a cell (one step), turning round (one step), or adding a
cell and turning round (two steps). No action is possible in a halting state. -/
inductive Step : ℕ → P.Cfg → P.Cfg → Prop
  | cell {q q' : P.State} {c c' : P.Cell} {b a : List P.Cell} :
      ¬ P.Halting q → (q', c') ∈ P.onCell q c → Step 1 ⟨q, b, c :: a⟩ ⟨q', c' :: b, a⟩
  | turn {q q' : P.State} {b : List P.Cell} :
      ¬ P.Halting q → (q', none) ∈ P.onMark q → Step 1 ⟨q, b, []⟩ ⟨q', [], b⟩
  | grow {q q' : P.State} {c : P.Cell} {b : List P.Cell} :
      ¬ P.Halting q → (q', some c) ∈ P.onMark q → Step 2 ⟨q, b, []⟩ ⟨q', [], c :: b⟩

/-- `P.ReachIn n c c'`: some sequence of actions of total cost `n` leads from `c` to `c'`. -/
inductive ReachIn : ℕ → P.Cfg → P.Cfg → Prop
  | refl (c : P.Cfg) : ReachIn 0 c c
  | tail {n m : ℕ} {c c' c'' : P.Cfg} :
      ReachIn n c c' → P.Step m c' c'' → ReachIn (n + m) c c''

/-- The accepting configurations: those in an accepting state, the existential ones with some
accepting successor, and the universal ones all of whose successors are accepting. -/
inductive Accepting : P.Cfg → Prop
  | accepting (c : P.Cfg) : P.kind c.state = .accepting → Accepting c
  | existential (c c' : P.Cfg) (n : ℕ) :
      P.kind c.state = .existential → P.Step n c c' → Accepting c' → Accepting c
  | universal (c : P.Cfg) :
      P.kind c.state = .universal → (∀ n c', P.Step n c c' → Accepting c') → Accepting c

/-- Every sequence of actions from `c` has total cost at most `t`. -/
def TimeBounded (t : ℕ) (c : P.Cfg) : Prop :=
  ∀ (n : ℕ) (c' : P.Cfg), P.ReachIn n c c' → n ≤ t

variable {P} in
/-- A path is empty or begins with an action. -/
theorem ReachIn.cases_head {n : ℕ} {c c' : P.Cfg} (h : P.ReachIn n c c') :
    (n = 0 ∧ c' = c) ∨
      ∃ m c₁ n', P.Step m c c₁ ∧ P.ReachIn n' c₁ c' ∧ n = m + n' := by
  induction h with
  | refl => exact .inl ⟨rfl, rfl⟩
  | tail _ hs ih =>
    rcases ih with ⟨rfl, rfl⟩ | ⟨m₁, c₁, n', hs₁, hr, rfl⟩
    · exact .inr ⟨_, _, 0, hs, .refl _, by omega⟩
    · exact .inr ⟨m₁, c₁, _, hs₁, hr.tail hs, by omega⟩

variable {P} in
/-- A configuration is bounded by `t` if every action from it costs `m` and leads to a
configuration that is bounded by some `t₁` with `m + t₁ ≤ t`. -/
theorem timeBounded_of_forall_step {t : ℕ} {c : P.Cfg}
    (h : ∀ m c₁, P.Step m c c₁ → ∃ t₁, P.TimeBounded t₁ c₁ ∧ m + t₁ ≤ t) :
    P.TimeBounded t c := by
  intro n c' hr
  rcases hr.cases_head with ⟨rfl, -⟩ | ⟨m, c₁, n', hs, hr', rfl⟩
  · exact Nat.zero_le _
  · obtain ⟨t₁, ht₁, hle⟩ := h m c₁ hs
    have := ht₁ _ _ hr'
    omega

/-! ### The Turing machine of a sweeping machine -/

/-- The states of the Turing machine: a state of the sweeping machine with the direction of
travel (`true` for rightwards), or the same data while a new cell is being added, in which case
the head is on the cell beyond the new cell and is about to write the blank there. -/
abbrev MState : Type := (P.State × Bool) ⊕ (P.State × Bool)

/-- The numbering of the states of the Turing machine. -/
noncomputable def stateEquiv : P.MState ≃ Fin (Fintype.card P.MState) :=
  Fintype.equivFin _

/-- The numbering of the letters of the Turing machine: the blank and the cells. -/
noncomputable def letterEquiv : Option P.Cell ≃ Fin (Fintype.card (Option P.Cell)) :=
  Fintype.equivFin _

/-- The direction of travel: rightwards for `true`, leftwards for `false`. -/
def dirOf : Bool → Dir
  | true => .right
  | false => .left

/-- The transitions of the Turing machine, on unnumbered states and letters. On a cell the
machine rewrites the cell and moves on. On the blank it either turns round, or writes a new cell
and steps onto the next cell outside the region; there it writes the blank, whatever it reads,
and turns round. -/
inductive Trans : P.MState → Option P.Cell → P.MState → Option P.Cell → Dir → Prop
  | cell {s s' : P.State} {r : Bool} {c c' : P.Cell} : (s', c') ∈ P.onCell s c →
      Trans (.inl (s, r)) (some c) (.inl (s', r)) (some c') (dirOf r)
  | turn {s s' : P.State} {r : Bool} : (s', none) ∈ P.onMark s →
      Trans (.inl (s, r)) none (.inl (s', !r)) none (dirOf (!r))
  | grow {s s' : P.State} {r : Bool} {c : P.Cell} : (s', some c) ∈ P.onMark s →
      Trans (.inl (s, r)) none (.inr (s', !r)) (some c) (dirOf r)
  | fix {s : P.State} {r : Bool} {a : Option P.Cell} :
      Trans (.inr (s, r)) a (.inl (s, r)) none (dirOf r)

/-- The alternating Turing machine of a sweeping machine. Its letters are the blank and the
cells; it starts travelling rightwards in the start state. -/
noncomputable def toATM : ATM where
  numStates := Fintype.card P.MState
  numLetters := Fintype.card (Option P.Cell)
  kind q :=
    match P.stateEquiv.symm q with
    | .inl (s, _) => P.kind s
    | .inr _ => .existential
  init := P.stateEquiv (.inl (P.start, true))
  blank := P.letterEquiv none
  δ q a := {t | P.Trans (P.stateEquiv.symm q) (P.letterEquiv.symm a)
    (P.stateEquiv.symm t.1) (P.letterEquiv.symm t.2.1) t.2.2}

/-- The numbering of the states, as a bijection onto the states of the Turing machine. -/
noncomputable def encS : P.MState ≃ P.toATM.State := P.stateEquiv

/-- The numbering of the letters, as a bijection onto the letters of the Turing machine. -/
noncomputable def encL : Option P.Cell ≃ P.toATM.Letter := P.letterEquiv

/-- The longest prefix of cells of a list of letters: it stops at the first blank. -/
def cells {C : Type} : List (Option C) → List C
  | some c :: l => c :: cells l
  | _ => []

/-- The region of an input word of the Turing machine: its longest blank-free prefix. -/
noncomputable def region (u : List P.toATM.Letter) : List P.Cell :=
  cells (u.map P.encL.symm)

/-- The letter of the Turing machine that stands for a cell. -/
noncomputable def cellLetter (c : P.Cell) : P.toATM.Letter :=
  P.encL (some c)

/-- The blank-free prefix of a list is not longer than the list. -/
theorem cells_length_le {C : Type} (l : List (Option C)) : (cells l).length ≤ l.length := by
  induction l with
  | nil => simp [cells]
  | cons a l ih => cases a <;> simp [cells]; omega

/-- The region of a word is no longer than the word. -/
theorem region_length_le (u : List P.toATM.Letter) : (P.region u).length ≤ u.length := by
  simpa [region] using cells_length_le (u.map P.encL.symm)

/-- A list without blanks is its own blank-free prefix. -/
theorem cells_map_some {C : Type} (l : List C) : cells (l.map some) = l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [cells, ih]

/-- The region of a word of cell letters consists of these cells. -/
theorem region_map_cellLetter (x : List P.Cell) : P.region (x.map P.cellLetter) = x := by
  have : (x.map P.cellLetter).map P.encL.symm = x.map some := by
    simp [cellLetter, Function.comp_def]
  rw [region, this, cells_map_some]

/-- A cell letter is not the blank. -/
theorem cellLetter_ne_blank (c : P.Cell) : P.cellLetter c ≠ P.toATM.blank := by
  have : P.toATM.blank = P.encL none := rfl
  simp [cellLetter, this]

/-- Distinct cells have distinct letters. -/
theorem cellLetter_injective : Function.Injective P.cellLetter := fun a b h => by
  simpa [cellLetter] using h

/-! ### The correspondence of configurations -/

/-- The unnumbered state of a configuration of the Turing machine. -/
noncomputable def st (κ : P.toATM.Config) : P.MState := P.encS.symm κ.state

/-- The unnumbered letter in a cell of the tape. -/
noncomputable def rd (κ : P.toATM.Config) (i : ℤ) : Option P.Cell :=
  P.encL.symm (κ.tape i)

/-- The transition with the given unnumbered state, letter and direction. -/
noncomputable def mkT (X : P.MState) (Y : Option P.Cell) (D : Dir) : P.toATM.Transition :=
  (P.encS X, P.encL Y, D)

/-- The change of the head position in one step of travel. -/
def sgn : Bool → ℤ
  | true => 1
  | false => -1

/-- The configuration `κ` of the Turing machine represents the configuration `c` of the sweeping
machine travelling in direction `r`: the states agree, the cells ahead lie from the head on in
the direction of travel and are followed by a blank, and the cells behind lie behind the head
and are followed by a blank. -/
structure Rep (c : P.Cfg) (r : Bool) (κ : P.toATM.Config) : Prop where
  /-- The states agree. -/
  state : P.st κ = .inl (c.state, r)
  /-- The cells ahead, followed by a blank. -/
  ahead : ∀ i : ℕ, i ≤ c.ahead.length → P.rd κ (κ.head + sgn r * i) = c.ahead[i]?
  /-- The cells behind, followed by a blank. -/
  behind : ∀ i : ℕ, i ≤ c.behind.length → P.rd κ (κ.head - sgn r * (i + 1)) = c.behind[i]?

/-- The configuration `κ` of the Turing machine is in the middle of adding a cell, and its
next configuration represents `c` travelling in direction `r`. -/
def MidRep (c : P.Cfg) (r : Bool) (κ : P.toATM.Config) : Prop :=
  P.st κ = .inr (c.state, r) ∧ P.Rep c r (κ.apply (P.mkT (.inl (c.state, r)) none (dirOf r)))

variable {P}

/-- The state after a transition is the state of the transition. -/
@[simp] theorem st_apply (κ : P.toATM.Config) (X : P.MState) (Y : Option P.Cell) (D : Dir) :
    P.st (κ.apply (P.mkT X Y D)) = X := by
  simp [st, mkT, ATM.Config.apply]

/-- After a transition the tape is changed only at the old position of the head, where it holds
the written letter. -/
theorem rd_apply (κ : P.toATM.Config) (X : P.MState) (Y : Option P.Cell) (D : Dir) (i : ℤ) :
    P.rd (κ.apply (P.mkT X Y D)) i = if i = κ.head then Y else P.rd κ i := by
  simp only [rd, mkT, ATM.Config.apply, Function.update_apply]
  split_ifs <;> simp

/-- A transition moves the head by one cell in its direction. -/
@[simp] theorem head_apply (κ : P.toATM.Config) (X : P.MState) (Y : Option P.Cell) (r : Bool) :
    (κ.apply (P.mkT X Y (dirOf r))).head = κ.head + sgn r := by
  cases r <;> simp [mkT, ATM.Config.apply, dirOf, sgn, sub_eq_add_neg]

/-- Every transition of the machine is given by its decoded state, letter and direction. -/
theorem mkT_eta (t : P.toATM.Transition) :
    t = P.mkT (P.encS.symm t.1) (P.encL.symm t.2.1) t.2.2 := by
  simp [mkT]

/-- The transitions of the machine at a configuration are those of the transition relation of the
sweeping machine on the decoded state and scanned letter. -/
theorem mem_δ {κ : P.toATM.Config} {X : P.MState} {Y : Option P.Cell} {D : Dir} :
    P.mkT X Y D ∈ P.toATM.δ κ.state κ.scanned ↔ P.Trans (P.st κ) (P.rd κ κ.head) X Y D := by
  change P.Trans (P.st κ) (P.rd κ κ.head) (P.encS.symm (P.encS X)) (P.encL.symm (P.encL Y)) D ↔ _
  simp

/-- A state of the machine that stands for a state of the sweeping machine has the kind of that
state. -/
theorem kind_eq_of_st_inl {κ : P.toATM.Config} {s : P.State} {r : Bool}
    (h : P.st κ = .inl (s, r)) : P.toATM.kind κ.state = P.kind s := by
  change (match P.st κ with
    | .inl (s, _) => P.kind s
    | .inr _ => .existential) = _
  rw [h]

/-- The intermediate states of growing are existential. -/
theorem kind_eq_of_st_inr {κ : P.toATM.Config} {s : P.State} {r : Bool}
    (h : P.st κ = .inr (s, r)) : P.toATM.kind κ.state = .existential := by
  change (match P.st κ with
    | .inl (s, _) => P.kind s
    | .inr _ => .existential) = _
  rw [h]

/-- The scanned letter of a representing configuration is the first cell ahead, or the blank if
there is none. -/
theorem Rep.scanned {c : P.Cfg} {r : Bool} {κ : P.toATM.Config} (h : P.Rep c r κ) :
    P.rd κ κ.head = c.ahead[0]? := by
  simpa using h.ahead 0 (Nat.zero_le _)

/-- A representing configuration halts exactly when the represented one does. -/
theorem Rep.halting_iff {c : P.Cfg} {r : Bool} {κ : P.toATM.Config} (h : P.Rep c r κ) :
    P.toATM.Halting κ.state ↔ P.Halting c.state := by
  simp [ATM.Halting, Halting, kind_eq_of_st_inl h.state]

/-- Rewriting the cell under the head and moving on preserves the representation. -/
theorem Rep.cell {q q' : P.State} {c c' : P.Cell} {b a : List P.Cell} {r : Bool}
    {κ : P.toATM.Config} (h : P.Rep ⟨q, b, c :: a⟩ r κ) :
    P.Rep ⟨q', c' :: b, a⟩ r (κ.apply (P.mkT (.inl (q', r)) (some c') (dirOf r))) := by
  refine ⟨by simp, fun i hi => ?_, fun i hi => ?_⟩
  · have h1 := h.ahead (i + 1) (by simpa using hi)
    rw [rd_apply, head_apply, if_neg (by cases r <;> simp [sgn] <;> omega)]
    rw [← List.getElem?_cons_succ (a := c), ← h1]
    congr 1
    push_cast
    ring
  · rw [rd_apply, head_apply]
    cases i with
    | zero => simp
    | succ j =>
      have h1 := h.behind j (by simpa using hi)
      rw [if_neg (by cases r <;> simp [sgn] <;> omega), List.getElem?_cons_succ, ← h1]
      congr 1
      push_cast
      ring

/-- Turning round on the blank preserves the representation. -/
theorem Rep.turn {q q' : P.State} {b : List P.Cell} {r : Bool} {κ : P.toATM.Config}
    (h : P.Rep ⟨q, b, []⟩ r κ) :
    P.Rep ⟨q', [], b⟩ (!r) (κ.apply (P.mkT (.inl (q', !r)) none (dirOf (!r)))) := by
  have h0 := h.scanned
  refine ⟨by simp, fun i hi => ?_, fun i hi => ?_⟩
  · have h1 := h.behind i hi
    rw [rd_apply, head_apply, ← h1]
    rw [if_neg (by cases r <;> simp [sgn] <;> omega)]
    congr 1
    cases r <;> simp [sgn] <;> ring
  · obtain rfl : i = 0 := by simpa using hi
    rw [rd_apply, head_apply, if_pos (by cases r <;> simp [sgn])]
    rfl

/-- Adding a cell and turning round, in two steps, preserves the representation. -/
theorem Rep.grow {q q' : P.State} {c : P.Cell} {b : List P.Cell} {r : Bool}
    {κ : P.toATM.Config} (h : P.Rep ⟨q, b, []⟩ r κ) :
    P.Rep ⟨q', [], c :: b⟩ (!r) ((κ.apply (P.mkT (.inr (q', !r)) (some c) (dirOf r))).apply
      (P.mkT (.inl (q', !r)) none (dirOf (!r)))) := by
  refine ⟨by simp, fun i hi => ?_, fun i hi => ?_⟩
  · simp only [rd_apply, head_apply]
    cases i with
    | zero =>
      rw [if_neg (by cases r <;> simp [sgn]), if_pos (by cases r <;> simp [sgn])]
      rfl
    | succ j =>
      have h1 := h.behind j (by simpa using hi)
      rw [if_neg (by cases r <;> simp [sgn] <;> omega),
        if_neg (by cases r <;> simp [sgn] <;> omega), List.getElem?_cons_succ, ← h1]
      congr 1
      cases r <;> simp [sgn] <;> ring
  · obtain rfl : i = 0 := by simpa using hi
    simp only [rd_apply, head_apply]
    rw [if_pos (by cases r <;> simp [sgn]; ring)]
    rfl

/-- The step that completes the addition of a cell. -/
theorem MidRep.step {c : P.Cfg} {r : Bool} {κ : P.toATM.Config} (h : P.MidRep c r κ) :
    P.toATM.Step κ (κ.apply (P.mkT (.inl (c.state, r)) none (dirOf r))) := by
  refine ⟨?_, _, mem_δ.mpr ?_, rfl⟩
  · simp [ATM.Halting, kind_eq_of_st_inr h.1]
  · rw [h.1]
    exact Trans.fix

/-- The step that completes the addition of a cell is the only possible one. -/
theorem MidRep.step_unique {c : P.Cfg} {r : Bool} {κ κ' : P.toATM.Config}
    (h : P.MidRep c r κ) (hs : P.toATM.Step κ κ') :
    κ' = κ.apply (P.mkT (.inl (c.state, r)) none (dirOf r)) := by
  obtain ⟨-, t, ht, rfl⟩ := hs
  rw [mkT_eta t] at ht ⊢
  generalize P.encS.symm t.1 = X, P.encL.symm t.2.1 = Y, t.2.2 = D at ht ⊢
  rw [mem_δ, h.1] at ht
  cases ht
  rfl

/-- Every action of the sweeping machine is performed by the Turing machine, in one step or
in two steps through a configuration in the middle of adding a cell. -/
theorem Rep.forward {c c' : P.Cfg} {r : Bool} {κ : P.toATM.Config} {n : ℕ}
    (h : P.Rep c r κ) (hs : P.Step n c c') :
    (n = 1 ∧ ∃ r' κ', P.toATM.Step κ κ' ∧ P.Rep c' r' κ') ∨
      (n = 2 ∧ ∃ r' κ', P.toATM.Step κ κ' ∧ P.MidRep c' r' κ') := by
  have hsc := h.scanned
  cases hs with
  | cell hh hm =>
    refine .inl ⟨rfl, r, _, ⟨fun hh' => hh (h.halting_iff.mp hh'), _, mem_δ.mpr ?_, rfl⟩, h.cell⟩
    rw [h.state, hsc]
    exact Trans.cell hm
  | turn hh hm =>
    refine .inl ⟨rfl, !r, _, ⟨fun hh' => hh (h.halting_iff.mp hh'), _, mem_δ.mpr ?_, rfl⟩, h.turn⟩
    rw [h.state, hsc]
    exact Trans.turn hm
  | grow hh hm =>
    refine .inr ⟨rfl, !r, _, ⟨fun hh' => hh (h.halting_iff.mp hh'), _, mem_δ.mpr ?_, rfl⟩,
      by simp, h.grow⟩
    rw [h.state, hsc]
    exact Trans.grow hm

/-- Every step of the Turing machine from a representing configuration performs an action of
the sweeping machine, or begins the addition of a cell. -/
theorem Rep.backward {c : P.Cfg} {r : Bool} {κ κ' : P.toATM.Config}
    (h : P.Rep c r κ) (hs : P.toATM.Step κ κ') :
    (∃ c' r', P.Step 1 c c' ∧ P.Rep c' r' κ') ∨ (∃ c' r', P.Step 2 c c' ∧ P.MidRep c' r' κ') := by
  obtain ⟨hh, t, ht, rfl⟩ := hs
  have hh' : ¬ P.Halting c.state := fun hc => hh (h.halting_iff.mpr hc)
  rw [mkT_eta t] at ht ⊢
  generalize P.encS.symm t.1 = X, P.encL.symm t.2.1 = Y, t.2.2 = D at ht ⊢
  rw [mem_δ, h.state, h.scanned] at ht
  obtain ⟨q, b, a⟩ := c
  cases a with
  | nil =>
    cases ht with
    | turn hm => exact .inl ⟨_, _, Step.turn hh' hm, h.turn⟩
    | grow hm => exact .inr ⟨⟨_, [], _ :: b⟩, _, Step.grow hh' hm, by simp, h.grow⟩
  | cons c a =>
    cases ht with
    | cell hm => exact .inl ⟨_, _, Step.cell hh' hm, h.cell⟩

/-! ### Acceptance and time -/

/-- If the machine accepts from a configuration that represents a configuration of the sweeping
machine, at a step or in the middle of growing, then the sweeping machine accepts from the
represented configuration. -/
theorem accepting_of_toATM {κ : P.toATM.Config} (hκ : P.toATM.Accepting κ) :
    (∀ c r, P.Rep c r κ → P.Accepting c) ∧ (∀ c r, P.MidRep c r κ → P.Accepting c) := by
  induction hκ with
  | accepting κ hk =>
    refine ⟨fun c r h => .accepting c ?_, fun c r h => ?_⟩
    · rw [← kind_eq_of_st_inl h.state, hk]
    · rw [kind_eq_of_st_inr h.1] at hk
      cases hk
  | existential κ κ' hk hs _ ih =>
    refine ⟨fun c r h => ?_, fun c r h => ?_⟩
    · have hk' : P.kind c.state = .existential := by rw [← kind_eq_of_st_inl h.state, hk]
      rcases h.backward hs with ⟨c', r', hs', h'⟩ | ⟨c', r', hs', h'⟩
      · exact .existential c c' 1 hk' hs' (ih.1 c' r' h')
      · exact .existential c c' 2 hk' hs' (ih.2 c' r' h')
    · rw [h.step_unique hs] at ih
      exact ih.1 c r h.2
  | universal κ hk _ ih =>
    refine ⟨fun c r h => ?_, fun c r h => ?_⟩
    · have hk' : P.kind c.state = .universal := by rw [← kind_eq_of_st_inl h.state, hk]
      refine .universal c hk' fun n c' hs => ?_
      rcases h.forward hs with ⟨-, r', κ', hs', h'⟩ | ⟨-, r', κ', hs', h'⟩
      · exact (ih κ' hs').1 c' r' h'
      · exact (ih κ' hs').2 c' r' h'
    · rw [kind_eq_of_st_inr h.1] at hk
      cases hk

/-- If the sweeping machine accepts from a configuration, the machine accepts from every
configuration that represents it. -/
theorem toATM_accepting_of {c : P.Cfg} (hc : P.Accepting c) :
    ∀ r κ, P.Rep c r κ → P.toATM.Accepting κ := by
  induction hc with
  | accepting c hk =>
    intro r κ h
    exact .accepting κ (by rw [kind_eq_of_st_inl h.state, hk])
  | existential c c' n hk hs _ ih =>
    intro r κ h
    have hk' : P.toATM.kind κ.state = .existential := by rw [kind_eq_of_st_inl h.state, hk]
    rcases h.forward hs with ⟨-, r', κ', hs', h'⟩ | ⟨-, r', κ', hs', h'⟩
    · exact .existential κ κ' hk' hs' (ih r' κ' h')
    · exact .existential κ κ' hk' hs'
        (.existential κ' _ (kind_eq_of_st_inr h'.1) h'.step (ih r' _ h'.2))
  | universal c hk _ ih =>
    intro r κ h
    have hk' : P.toATM.kind κ.state = .universal := by rw [kind_eq_of_st_inl h.state, hk]
    refine .universal κ hk' fun κ' hs => ?_
    rcases h.backward hs with ⟨c', r', hs', h'⟩ | ⟨c', r', hs', h'⟩
    · exact ih 1 c' hs' r' κ' h'
    · exact .existential κ' _ (kind_eq_of_st_inr h'.1) h'.step (ih 2 c' hs' r' _ h'.2)

/-- A configuration of the Turing machine that represents a configuration of the sweeping
machine is accepting exactly when the latter is. -/
theorem Rep.accepting_iff {c : P.Cfg} {r : Bool} {κ : P.toATM.Config} (h : P.Rep c r κ) :
    P.toATM.Accepting κ ↔ P.Accepting c :=
  ⟨fun hκ => (accepting_of_toATM hκ).1 c r h, fun hc => toATM_accepting_of hc r κ h⟩

/-- A configuration reached by the machine in `j` steps from a representing configuration
represents a configuration reached by the sweeping machine in `j` steps, or is in the middle of a
growing step that completes a path of `j + 1` steps. -/
theorem Rep.reachIn {c : P.Cfg} {r : Bool} {κ κ' : P.toATM.Config} {j : ℕ}
    (h : P.Rep c r κ) (hr : P.toATM.ReachIn j κ κ') :
    (∃ c' r', P.Rep c' r' κ' ∧ P.ReachIn j c c') ∨
      (∃ c' r', P.MidRep c' r' κ' ∧ P.ReachIn (j + 1) c c') := by
  induction hr with
  | zero => exact .inl ⟨c, r, h, .refl c⟩
  | succ _ hs ih =>
    rcases ih h with ⟨c', r', h', hr'⟩ | ⟨c', r', h', hr'⟩
    · rcases h'.backward hs with ⟨c'', r'', hs', h''⟩ | ⟨c'', r'', hs', h''⟩
      · exact .inl ⟨c'', r'', h'', hr'.tail hs'⟩
      · exact .inr ⟨c'', r'', h'', hr'.tail hs'⟩
    · rw [h'.step_unique hs]
      exact .inl ⟨c', r', h'.2, hr'⟩

/-- A computation path of the Turing machine from a representing configuration has at most `t`
steps if all weighted paths of the sweeping machine from the represented configuration cost at
most `t`. -/
theorem Rep.reachIn_le {c : P.Cfg} {r : Bool} {κ κ' : P.toATM.Config} {j t : ℕ}
    (h : P.Rep c r κ) (ht : P.TimeBounded t c) (hr : P.toATM.ReachIn j κ κ') : j ≤ t := by
  rcases h.reachIn hr with ⟨c', -, -, hr'⟩ | ⟨c', -, -, hr'⟩
  · exact ht _ _ hr'
  · have := ht _ _ hr'
    omega

/-! ### The initial configuration -/

/-- Up to the end of its blank-free prefix, a list agrees with this prefix, the first position
after the prefix being blank. -/
theorem getElem?_cells {C : Type} (l : List (Option C)) (i : ℕ) (hi : i ≤ (cells l).length) :
    (l[i]?).getD none = (cells l)[i]? := by
  induction l generalizing i with
  | nil => simp [cells]
  | cons a l ih =>
    cases a with
    | none =>
      obtain rfl : i = 0 := by simpa [cells] using hi
      simp [cells]
    | some c =>
      cases i with
      | zero => simp [cells]
      | succ j => simpa [cells] using ih j (by simpa [cells] using hi)

variable (P)

/-- The initial configuration of the Turing machine on a word represents the start
configuration of the sweeping machine on the region of the word. -/
theorem rep_initial (u : List P.toATM.Letter) :
    P.Rep ⟨P.start, [], P.region u⟩ true (P.toATM.initial u) := by
  have hb : P.toATM.blank = P.encL none := rfl
  have hi0 : P.toATM.init = P.encS (.inl (P.start, true)) := rfl
  refine ⟨by simp [st, ATM.initial, hi0], fun i hi => ?_, fun i hi => ?_⟩
  · change P.rd (P.toATM.initial u) ((0 : ℤ) + sgn true * i) = (P.region u)[i]?
    rw [region, ← getElem?_cells _ i hi]
    simp only [rd, ATM.initial, sgn, one_mul, zero_add, Int.natCast_nonneg, if_true,
      Int.toNat_natCast, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases u[i]? <;> simp [hb]
  · obtain rfl : i = 0 := by simpa using hi
    simp [rd, ATM.initial, sgn, hb]

/-- The Turing machine accepts a word exactly when the sweeping machine accepts the region of
the word from its start configuration. -/
theorem toATM_accepts_iff (u : List P.toATM.Letter) :
    P.toATM.Accepts u ↔ P.Accepting ⟨P.start, [], P.region u⟩ :=
  (P.rep_initial u).accepting_iff

/-- If all weighted paths of the sweeping machine on the region of a word have cost at most
`t`, then all computation paths of the Turing machine on the word have at most `t` steps. -/
theorem toATM_reachIn_le (u : List P.toATM.Letter) (t : ℕ)
    (ht : P.TimeBounded t ⟨P.start, [], P.region u⟩) (j : ℕ) (κ : P.toATM.Config)
    (hr : P.toATM.ReachIn j (P.toATM.initial u) κ) : j ≤ t :=
  (P.rep_initial u).reachIn_le ht hr

end Sweeper

end Lax238815Proofs.Alternation.SpaceInTime
