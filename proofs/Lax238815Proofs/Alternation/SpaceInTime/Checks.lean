import Lax238815Proofs.Alternation.SpaceInTime.Cells

/-!
# The finite-state checks on configuration tracks

Two checks on configuration tracks are made by one sweep each, that is, by a deterministic
finite automaton that reads, cell by cell, the input track and one or two configuration tracks.

The *terminal check* reads the input track and one configuration track. It accepts if the track
has exactly one mark of the input head, on a cell of the input, and exactly one cell with a
control state, and if the machine `N` has no action for this state, the input symbol at the
marked cell and the work symbol under the work head, and the state is accepting.

The *step check* reads the input track and two configuration tracks, the source and the target.
One automaton follows the marks of the input head on the two tracks and finds out the scanned
input symbol and by how much the input head has moved; a second automaton does the same for the
work head and also checks that the work symbols agree except under the work head of the source.
At the end the check accepts if some action of `N` explains what the two automata have seen.
In the same sweep the equality of the two tracks is tested.
-/

namespace Lax238815Proofs.Alternation.SpaceInTime

open Lax434930.SpaceMachines Lax434930.PolynomialTime

/-- What an automaton knows about something that must occur exactly once: not seen yet, seen
once with the value `a`, or failed. -/
inductive Once (α : Type) : Type
  | none
  | one (a : α)
  | fail
  deriving Fintype

variable {N : Machine}

/-! ### The terminal check -/

/-- The states of the terminal check: the input symbol at the mark of the input head, and the
control state with the work symbol under the work head, each to be seen exactly once. -/
abbrev TermState (N : Machine) : Type := Once InputSymbol × Once (N.Q × N.Γ)

/-- The initial state of the terminal check. -/
def termInit : TermState N := (.none, .none)

/-- One step of the terminal check, on the content `i` of the input track and the symbol `b`
of the configuration track. -/
def termStep (s : TermState N) (i : Option InputSymbol) (b : Sym N) : TermState N :=
  (if b.inHead then
      (match s.1, i with
        | .none, some i => .one i
        | _, _ => .fail)
    else s.1,
    match b.head with
    | some q =>
      (match s.2 with
        | .none => .one (q, b.work)
        | _ => .fail)
    | Option.none => s.2)

/-- The final states of the terminal check that accept: both heads were seen exactly once, the
machine has no action in this situation, and the control state is accepting. -/
def termAccept (s : TermState N) : Bool :=
  match s with
  | (.one i, .one (q, g)) => decide ((N.transition q i g).card = 0) && N.accept q
  | _ => false

/-- The final state of the terminal check on an input track and a configuration track. -/
def termRun (I : List (Option InputSymbol)) (B : List (Sym N)) : TermState N :=
  (List.zip I B).foldl (fun s t => termStep s t.1 t.2) termInit

/-- The terminal check accepts the configuration track `B` over the input track `I`. -/
def termOK (I : List (Option InputSymbol)) (B : List (Sym N)) : Prop :=
  B.length = I.length ∧ termAccept (termRun I B) = true

/-! ### The step check -/

/-- The states of the automaton that follows the input head: nothing seen; the mark of the
target seen on the previous cell; the mark of the source seen on the previous cell, with its
input symbol; both seen, with the scanned input symbol and the move of the head; failed. -/
inductive IHState : Type
  | start
  | betaFirst
  | alphaFirst (i : InputSymbol)
  | done (i : InputSymbol) (m : Move)
  | fail
  deriving Fintype

/-- One step of the automaton for the input head, on the content `i` of the input track and
the marks `ha` of the source and `hb` of the target. -/
def ihStep (s : IHState) (i : Option InputSymbol) (ha hb : Bool) : IHState :=
  match s, ha, hb with
  | .start, false, false => .start
  | .start, true, true =>
    (match i with
      | some i => .done i .stay
      | none => .fail)
  | .start, true, false =>
    (match i with
      | some i => .alphaFirst i
      | none => .fail)
  | .start, false, true => .betaFirst
  | .betaFirst, true, false =>
    (match i with
      | some i => .done i .left
      | none => .fail)
  | .alphaFirst i, false, true => .done i .right
  | .done i m, false, false => .done i m
  | _, _, _ => .fail

/-- The states of the automaton that follows the work head: nothing seen; the state of the
target seen on the previous cell; the state `q` of the source seen on the previous cell, with
the work symbol `g` there, the symbol `g'` written there, and whether that cell was the first;
both seen, with the state `q` and symbol `g` of the source, the written symbol `g'`, the new
state `q'`, the move of the head, and whether the head of the source was on the first cell;
failed. -/
inductive WHState (N : Machine) : Type
  | start
  | betaFirst (q' : N.Q)
  | alphaFirst (q : N.Q) (g g' : N.Γ) (z : Bool)
  | done (q : N.Q) (g g' : N.Γ) (q' : N.Q) (m : Move) (z : Bool)
  | fail
  deriving Fintype

/-- One step of the automaton for the work head, on the symbols `a` of the source and `b` of
the target; `first` tells whether the cell is the first cell of the region. -/
def whStep [DecidableEq N.Γ] (s : WHState N) (first : Bool) (a b : Sym N) : WHState N :=
  match s, a.head, b.head with
  | .start, none, none => if a.work = b.work then .start else .fail
  | .start, some q, some q' => .done q a.work b.work q' .stay first
  | .start, some q, none => .alphaFirst q a.work b.work first
  | .start, none, some q' => if a.work = b.work then .betaFirst q' else .fail
  | .betaFirst q', some q, none => .done q a.work b.work q' .left false
  | .alphaFirst q g g' z, none, some q' =>
    if a.work = b.work then .done q g g' q' .right z else .fail
  | .done q g g' q' m z, none, none => if a.work = b.work then .done q g g' q' m z else .fail
  | _, _, _ => .fail

/-- The move of the input head that the move `m` causes when the head scans `i`: a move to the
left on the left endmarker and a move to the right on the right endmarker leave the head in
place. -/
def effI (m : Move) (i : InputSymbol) : Move :=
  match m, i with
  | .left, .leftEnd => .stay
  | .right, .rightEnd => .stay
  | m, _ => m

/-- The move of the work head that the move `m` causes: a move to the left on the first cell
(`z` true) leaves the head in place. -/
def effW (m : Move) (z : Bool) : Move :=
  match m, z with
  | .left, true => .stay
  | m, _ => m

/-- The states of the step check: whether the two tracks have been equal so far, whether the
next cell is the first, and the states of the two automata. -/
abbrev FinalState (N : Machine) : Type := Bool × Bool × IHState × WHState N

/-- The initial state of the step check. -/
def finalInit : FinalState N := (true, true, .start, .start)

/-- One step of the step check, on the content `i` of the input track and the symbols `a` of
the source and `b` of the target. -/
def finalStep [DecidableEq N.Γ] [DecidableEq N.Q] (s : FinalState N) (i : Option InputSymbol)
    (a b : Sym N) : FinalState N :=
  (s.1 && decide (a = b), false, ihStep s.2.2.1 i a.inHead b.inHead, whStep s.2.2.2 s.2.1 a b)

/-- The final states of the step check in which the target is a successor of the source: both
automata have seen both heads, and some action of `N` for the observed state, input symbol and
work symbol yields the observed new state, written symbol and moves. -/
def succAccept [DecidableEq N.Γ] [DecidableEq N.Q] (s : FinalState N) : Bool :=
  match s.2.2.1, s.2.2.2 with
  | .done i mi, .done q g g' q' mw z =>
    decide (∃ a ∈ N.transition q i g,
      a.state = q' ∧ a.write = g' ∧ effI a.inputMove i = mi ∧ effW a.workMove z = mw)
  | _, _ => false

/-- The final states of the step check that accept: the tracks are equal, or the target is a
successor of the source. -/
def finalOK [DecidableEq N.Γ] [DecidableEq N.Q] (s : FinalState N) : Bool :=
  s.1 || succAccept s

/-- The final state of the step check on an input track and two configuration tracks. -/
def finalRun [DecidableEq N.Γ] [DecidableEq N.Q] (I : List (Option InputSymbol))
    (A B : List (Sym N)) : FinalState N :=
  (List.zip I (List.zip A B)).foldl (fun s t => finalStep s t.1 t.2.1 t.2.2) finalInit

/-- The step relation on configuration tracks over the input track `I`: both tracks are as
long as `I`, and the step check finds the track `B` to be a successor of the track `A`. -/
def stepRel [DecidableEq N.Γ] [DecidableEq N.Q] (I : List (Option InputSymbol))
    (A B : List (Sym N)) : Prop :=
  A.length = I.length ∧ B.length = I.length ∧ succAccept (finalRun I A B) = true

/-- After the step check has read a list of cells, the flag of its equality test is the old
flag and, in addition, records whether all the cells read have equal symbols on the two
configuration tracks. -/
theorem foldl_finalStep_fst [DecidableEq N.Γ] [DecidableEq N.Q] (s : FinalState N)
    (l : List (Option InputSymbol × Sym N × Sym N)) :
    (l.foldl (fun s t => finalStep s t.1 t.2.1 t.2.2) s).1 =
      (s.1 && l.all fun t => decide (t.2.1 = t.2.2)) := by
  induction l generalizing s with
  | nil => simp
  | cons t l ih =>
    rw [List.foldl_cons, ih, List.all_cons]
    simp [finalStep, Bool.and_assoc]

/-- In the step check, the equality test succeeds exactly on equal tracks. -/
theorem finalRun_fst_iff [DecidableEq N.Γ] [DecidableEq N.Q] (I : List (Option InputSymbol))
    (A B : List (Sym N)) (hA : A.length = I.length) (hB : B.length = I.length) :
    (finalRun I A B).1 = true ↔ A = B := by
  rw [finalRun, foldl_finalStep_fst]
  simp only [finalInit, Bool.true_and]
  induction I generalizing A B with
  | nil =>
    obtain rfl := List.length_eq_zero_iff.mp hA
    obtain rfl := List.length_eq_zero_iff.mp hB
    simp
  | cons i I ih =>
    cases A with
    | nil => simp at hA
    | cons a A =>
      cases B with
      | nil => simp at hB
      | cons b B =>
        have := ih A B (by simpa using hA) (by simpa using hB)
        simp [this]

end Lax238815Proofs.Alternation.SpaceInTime
