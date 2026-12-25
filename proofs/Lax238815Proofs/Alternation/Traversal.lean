import Lax238815Proofs.Alternation.Evaluation
import Lax238815Proofs.Alternation.StraightCode
import Mathlib.Data.Fintype.Sigma

/-!
# The depth-first traversal of the computation tree

A deterministic procedure with three stacks that evaluates the computation tree of an
alternating machine below a configuration, in the stack language of lax-434930.

The current configuration of the machine is kept as the state and the scanned letter, in the
finite control, and two stacks of letters: the cells to the left of the head and the cells
to the right of the head, nearest cell on top; cells beyond the stacks are blank. A third
stack holds the path from the root: one frame per step, with the state and the scanned
letter of the parent, the transition taken, and whether the stack ahead of the head was
empty, which is what is needed to undo the step exactly.

One round (`body`) does one of three things, by the phase in the control:

* `down`: enter a configuration; a halting state returns its value, otherwise the first
  applicable transition becomes the candidate;
* `next`: if no candidate is left, or the value accumulated so far decides the state (true
  for an existential state, false for a universal one), return the value; otherwise apply
  the candidate and enter the successor;
* `up`: return a value to the parent: undo the step recorded in the top frame and make the
  transition that follows the recorded one the candidate; with an empty path, halt.

The rounds are loop-free, so their effect is the function `eff w (body M)`; the lemmas
`step_*` compute it in the six cases. `reach_eval` is the correctness statement: from a
configuration all of whose computation paths have at most `n` steps, the rounds lead back to
the same configuration and the same path with the value `evalC M n`, and meanwhile each of
the three stacks grows by at most `n`.
-/

namespace Lax238815Proofs.Alternation.TimeInSpace

open Lax238815.Machines
open Lax434930.PolynomialTime Lax434930.SpaceMachines
open Lax434930Proofs.SavitchProofs.StackLanguage

-- The `Fintype` deriving handler needs this option.
set_option backward.isDefEq.respectTransparency false in
/-- The phases of the traversal: `scan` and `load` copy the input, `down` enters a
configuration, `next` chooses the next successor to visit, `up` returns a value to the
parent, and `halt` ends the traversal. -/
inductive Mode
  /-- Moving the input head to the right endmarker. -/
  | scan
  /-- Copying the input on the right stack. -/
  | load
  /-- Entering a configuration. -/
  | down
  /-- Choosing the next successor to visit. -/
  | next
  /-- Returning a value to the parent. -/
  | up
  /-- The traversal has ended. -/
  | halt
  deriving DecidableEq, Fintype

-- The `Fintype` deriving handler needs this option.
set_option backward.isDefEq.respectTransparency false in
/-- The three stacks: the tape to the left of the head, the tape to the right of the head,
and the path from the root to the current configuration. -/
inductive Stk
  /-- The cells to the left of the head, nearest on top. -/
  | left
  /-- The cells to the right of the head, nearest on top. -/
  | right
  /-- The frames of the path, latest on top. -/
  | path
  deriving DecidableEq, Fintype

variable (M : ATM)

/-- A frame of the path: the state and the scanned letter of the parent, the transition
taken, and whether the stack ahead of the head was empty when it was taken. -/
abbrev Frame : Type := M.State × M.Letter × M.Transition × Bool

/-- The stack symbols: tape letters and frames of the path. -/
abbrev StackSymbol : Type := M.Letter ⊕ Frame M

-- The `Fintype` deriving handler needs these options; the control has seven fields.
set_option backward.isDefEq.respectTransparency false in
set_option synthInstance.maxSize 2000 in
/-- The finite control of the traversal: the phase, the state of the machine, the scanned
letter, the value being returned or accumulated, the next transition to try, and two
registers for a popped letter and a popped frame. -/
structure Ctl where
  /-- The phase. -/
  mode : Mode
  /-- The state of the simulated machine. -/
  q : M.State
  /-- The letter under the head of the simulated machine. -/
  a : M.Letter
  /-- The value returned by the last visited successor, or accumulated so far. -/
  b : Bool
  /-- The next transition to try. -/
  cand : Option M.Transition
  /-- A register for a popped letter. -/
  reg : Option M.Letter
  /-- A register for a popped frame. -/
  fr : Option (Frame M)
  deriving Fintype

variable {M}

/-- The data of the stack program: a control state, a position of the input head, the two
halves of the tape as stacks of letters, and the path as a stack of frames. -/
def conf (s : Ctl M) (i : ℕ) (L R : List M.Letter) (P : List (Frame M)) :
    Data Stk (StackSymbol M) (Ctl M) :=
  ⟨s, i, fun k =>
    match k with
    | .left => L.map .inl
    | .right => R.map .inl
    | .path => P.map .inr⟩

section ConfLemmas

variable (s : Ctl M) (i : ℕ) (L R : List M.Letter) (P : List (Frame M))

/-- The control state of `conf`. -/
@[simp] lemma conf_state : (conf s i L R P).state = s := rfl

/-- The input head of `conf`. -/
@[simp] lemma conf_inputHead : (conf s i L R P).inputHead = i := rfl

/-- The left stack of `conf`. -/
@[simp] lemma conf_store_left : (conf s i L R P).store .left = L.map .inl := rfl

/-- The right stack of `conf`. -/
@[simp] lemma conf_store_right : (conf s i L R P).store .right = R.map .inl := rfl

/-- The path stack of `conf`. -/
@[simp] lemma conf_store_path : (conf s i L R P).store .path = P.map .inr := rfl

/-- An assignment changes the control state only. -/
@[simp] lemma assigned_conf (s' : Ctl M) : assigned (conf s i L R P) s' = conf s' i L R P := rfl

/-- A move of the input head changes its position only. -/
@[simp] lemma moved_conf (w : Word) (m : Move) :
    moved w (conf s i L R P) m = conf s (min (m.apply i) (w.length + 1)) L R P := rfl

/-- Pushing a letter on the left stack. -/
@[simp] lemma pushed_left (x : M.Letter) :
    pushed (conf s i L R P) .left (.inl x) = conf s i (x :: L) R P := by
  simp only [pushed, conf]
  congr 1
  funext k
  cases k <;> simp

/-- Pushing a letter on the right stack. -/
@[simp] lemma pushed_right (x : M.Letter) :
    pushed (conf s i L R P) .right (.inl x) = conf s i L (x :: R) P := by
  simp only [pushed, conf]
  congr 1
  funext k
  cases k <;> simp

/-- Pushing a frame on the path stack. -/
@[simp] lemma pushed_path (x : Frame M) :
    pushed (conf s i L R P) .path (.inr x) = conf s i L R (x :: P) := by
  simp only [pushed, conf]
  congr 1
  funext k
  cases k <;> simp

/-- Popping the left stack. -/
@[simp] lemma popped_left (f : Ctl M → Option (StackSymbol M) → Ctl M) :
    popped (conf s i L R P) .left f = conf (f s (L.head?.map .inl)) i L.tail R P := by
  simp only [popped, conf]
  congr 1
  · simp
  · funext k
    cases k <;> simp

/-- Popping the right stack. -/
@[simp] lemma popped_right (f : Ctl M → Option (StackSymbol M) → Ctl M) :
    popped (conf s i L R P) .right f = conf (f s (R.head?.map .inl)) i L R.tail P := by
  simp only [popped, conf]
  congr 1
  · simp
  · funext k
    cases k <;> simp

/-- Popping the path stack. -/
@[simp] lemma popped_path (f : Ctl M → Option (StackSymbol M) → Ctl M) :
    popped (conf s i L R P) .path f = conf (f s (P.head?.map .inr)) i L R P.tail := by
  simp only [popped, conf]
  congr 1
  · simp
  · funext k
    cases k <;> simp

end ConfLemmas

/-- The letter of a popped symbol, if it is a letter. -/
def letterOf (o : Option (StackSymbol M)) : Option M.Letter := o.bind Sum.getLeft?

/-- The frame of a popped symbol, if it is a frame. -/
def frameOf (o : Option (StackSymbol M)) : Option (Frame M) := o.bind Sum.getRight?

/-- A popped letter is recovered. -/
@[simp] lemma letterOf_map (o : Option M.Letter) :
    letterOf (o.map (Sum.inl : M.Letter → StackSymbol M)) = o := by
  cases o <;> rfl

/-- A popped frame is recovered. -/
@[simp] lemma frameOf_map (o : Option (Frame M)) :
    frameOf (o.map (Sum.inr : Frame M → StackSymbol M)) = o := by
  cases o <;> rfl

/-- No letter is popped from an empty stack. -/
@[simp] lemma letterOf_none : letterOf (none : Option (StackSymbol M)) = none := rfl

/-- No frame is popped from an empty stack. -/
@[simp] lemma frameOf_none : frameOf (none : Option (StackSymbol M)) = none := rfl

/-- A popped letter is recovered. -/
@[simp] lemma letterOf_inl (x : M.Letter) :
    letterOf (some (Sum.inl x : StackSymbol M)) = some x := rfl

/-- A popped frame is recovered. -/
@[simp] lemma frameOf_inr (x : Frame M) : frameOf (some (Sum.inr x : StackSymbol M)) = some x := rfl

/-- The stack that holds the cells ahead of the head, for a move in the given direction. -/
def ahead : Dir → Stk
  | .left => .left
  | .right => .right

/-- The stack that receives the cell left behind, for a move in the given direction. -/
def behind : Dir → Stk
  | .left => .right
  | .right => .left

/-- The value that decides a state at once: true for an existential state, false for a
universal one. -/
def absorbing : StateKind → Bool
  | .existential => true
  | _ => false

/-- The element that follows the first occurrence of `x` in the list `l`. -/
def nextAfter {α : Type} [DecidableEq α] (l : List α) (x : α) : Option α :=
  ((l.dropWhile fun y => decide (y ≠ x)).tail).head?

/-- In a list without repetition, the element after `x` is the head of what follows `x`. -/
lemma nextAfter_append {α : Type} [DecidableEq α] (pre rest : List α) (x : α)
    (h : x ∉ pre) : nextAfter (pre ++ x :: rest) x = rest.head? := by
  induction pre with
  | nil => simp [nextAfter]
  | cons y pre ih =>
    have hy : y ≠ x := fun e => h (by simp [e])
    have := ih (fun hx => h (by simp [hx]))
    simpa [nextAfter, hy] using this

/-- The transition to try: the candidate of the control, with an arbitrary default. -/
def Ctl.tr (s : Ctl M) : M.Transition := s.cand.getD (s.q, s.a, .right)

/-- The frame in the register of the control, with an arbitrary default. -/
def Ctl.frame (s : Ctl M) : Frame M := s.fr.getD (s.q, s.a, (s.q, s.a, .right), true)

variable (M)

/-- Entering a configuration: a halting state returns its value at once; otherwise the value
accumulated so far is the neutral one and the first applicable transition is the
candidate. -/
noncomputable def downCode : Command Stk (StackSymbol M) (Ctl M) :=
  .assign fun s =>
    match haltValue (M.kind s.q) with
    | some v => {s with mode := .up, b := v}
    | none =>
      {s with mode := .next, b := !absorbing (M.kind s.q), cand := (transitions M s.q s.a).head?}

/-- Applying the candidate transition: the written letter goes to the stack behind the head,
the new scanned letter comes from the stack ahead (a blank if that stack is empty), and a
frame with what is needed to undo the step goes to the path. -/
def forwardCode : Command Stk (StackSymbol M) (Ctl M) :=
  .seq (.push (fun s => behind s.tr.2.2) (fun s => .inl s.tr.2.1))
    (.seq (.pop (fun s => ahead s.tr.2.2) (fun s o => {s with reg := letterOf o}))
      (.seq (.push (fun _ => .path) (fun s => .inr (s.q, s.a, s.tr, s.reg.isNone)))
        (.assign fun s =>
          {s with mode := .down, q := s.tr.1, a := s.reg.getD M.blank, b := false,
                  cand := none, reg := none})))

/-- Choosing the next successor: if there is no candidate, or the accumulated value already
decides the state, return it; otherwise apply the candidate. -/
def nextCode : Command Stk (StackSymbol M) (Ctl M) :=
  .branch (fun s => s.cand.isNone || (s.b == absorbing (M.kind s.q)))
    (.assign fun s => {s with mode := .up, cand := none})
    (forwardCode M)

/-- Returning to the parent: with an empty path the traversal halts; otherwise the top frame
is popped, the step it records is undone, and the transition after the recorded one becomes
the candidate. -/
noncomputable def upCode : Command Stk (StackSymbol M) (Ctl M) :=
  .seq (.pop (fun _ => .path) (fun s o => {s with fr := frameOf o}))
    (.branch (fun s => s.fr.isNone)
      (.assign fun s => {s with mode := .halt})
      (.seq (.branch (fun s => s.frame.2.2.2) .skip
          (.push (fun s => ahead s.frame.2.2.1.2.2) (fun s => .inl s.a)))
        (.seq (.pop (fun s => behind s.frame.2.2.1.2.2) (fun s _ => s))
          (.assign fun s =>
            {s with mode := .next, q := s.frame.1, a := s.frame.2.1,
                    cand := nextAfter (transitions M s.frame.1 s.frame.2.1) s.frame.2.2.1,
                    fr := none}))))

/-- One round of the traversal, by the phase. -/
noncomputable def body : Command Stk (StackSymbol M) (Ctl M) :=
  .branch (fun s => decide (s.mode = .down)) (downCode M)
    (.branch (fun s => decide (s.mode = .next)) (nextCode M) (upCode M))

/-- A round of the traversal contains no loop. -/
lemma straight_body : Straight (body M) := by
  simp [body, downCode, nextCode, forwardCode, upCode, Straight]

/-- The largest number of pushes on a branch of a round of the traversal is two. -/
lemma pushes_body : pushes (body M) = 2 := by
  simp [body, downCode, nextCode, forwardCode, upCode, pushes]

variable {M}

/-- The left stack after the transition `t`. -/
def fwdLeft (t : M.Transition) (L : List M.Letter) : List M.Letter :=
  match t.2.2 with
  | .right => t.2.1 :: L
  | .left => L.tail

/-- The right stack after the transition `t`. -/
def fwdRight (t : M.Transition) (R : List M.Letter) : List M.Letter :=
  match t.2.2 with
  | .right => R.tail
  | .left => t.2.1 :: R

/-- The top of the stack ahead of the head before the transition `t`, if any: the letter
scanned after the transition. -/
def fwdHead (t : M.Transition) (L R : List M.Letter) : Option M.Letter :=
  match t.2.2 with
  | .right => R.head?
  | .left => L.head?

/-- The control state on entering a configuration. -/
def ctlDown (q : M.State) (a : M.Letter) : Ctl M := ⟨.down, q, a, false, none, none, none⟩

/-- The control state on choosing the next successor. -/
def ctlNext (q : M.State) (a : M.Letter) (b : Bool) (cand : Option M.Transition) : Ctl M :=
  ⟨.next, q, a, b, cand, none, none⟩

/-- The control state on returning the value `b`. -/
def ctlUp (q : M.State) (a : M.Letter) (b : Bool) : Ctl M := ⟨.up, q, a, b, none, none, none⟩

/-- The control state after the traversal, with the value `b`. -/
def ctlHalt (q : M.State) (a : M.Letter) (b : Bool) : Ctl M := ⟨.halt, q, a, b, none, none, none⟩

section Steps

variable (w : Word) (i : ℕ) (q : M.State) (a : M.Letter) (L R : List M.Letter)
  (P : List (Frame M))

/-- A round on entering a halting state returns its value. -/
lemma step_down_halt {v : Bool} (h : haltValue (M.kind q) = some v) :
    eff w (body M) (conf (ctlDown q a) i L R P) = conf (ctlUp q a v) i L R P := by
  simp [body, downCode, eff, ctlDown, ctlUp, h]

/-- A round on entering a non-halting state starts the choice of successors. -/
lemma step_down_open (h : haltValue (M.kind q) = none) :
    eff w (body M) (conf (ctlDown q a) i L R P) =
      conf (ctlNext q a (!absorbing (M.kind q)) (transitions M q a).head?) i L R P := by
  simp [body, downCode, eff, ctlDown, ctlNext, h]

/-- A round with no candidate left, or with a value that decides the state, returns the
value. -/
lemma step_next_return (b : Bool) (cand : Option M.Transition)
    (h : cand = none ∨ b = absorbing (M.kind q)) :
    eff w (body M) (conf (ctlNext q a b cand) i L R P) = conf (ctlUp q a b) i L R P := by
  have h' : (cand.isNone || (b == absorbing (M.kind q))) = true := by
    rcases h with h | h <;> simp [h]
  simp [body, nextCode, eff, ctlNext, ctlUp, h']

/-- A round with a candidate and an undecided value applies the candidate. -/
lemma step_next_forward (b : Bool) (t : M.Transition) (h : b ≠ absorbing (M.kind q)) :
    eff w (body M) (conf (ctlNext q a b (some t)) i L R P) =
      conf (ctlDown t.1 ((fwdHead t L R).getD M.blank)) i (fwdLeft t L) (fwdRight t R)
        ((q, a, t, (fwdHead t L R).isNone) :: P) := by
  obtain ⟨q', a', d⟩ := t
  cases d <;>
    simp [body, nextCode, forwardCode, eff, ctlNext, ctlDown, h, Ctl.tr, ahead, behind, fwdLeft,
      fwdRight, fwdHead]

/-- A round on returning with an empty path halts. -/
lemma step_up_halt (b : Bool) :
    eff w (body M) (conf (ctlUp q a b) i L R []) = conf (ctlHalt q a b) i L R [] := by
  simp [body, upCode, eff, ctlUp, ctlHalt]

/-- A round on returning to a parent undoes the transition and makes the following
transition the candidate. -/
lemma step_up_undo (b : Bool) (t : M.Transition) :
    eff w (body M) (conf (ctlUp t.1 ((fwdHead t L R).getD M.blank) b) i (fwdLeft t L)
        (fwdRight t R) ((q, a, t, (fwdHead t L R).isNone) :: P)) =
      conf (ctlNext q a b (nextAfter (transitions M q a) t)) i L R P := by
  obtain ⟨q', a', d⟩ := t
  cases d
  · cases L <;>
      simp [body, upCode, eff, ctlNext, ctlUp, Ctl.frame, ahead, behind, fwdLeft, fwdRight, fwdHead]
  · cases R <;>
      simp [body, upCode, eff, ctlNext, ctlUp, Ctl.frame, ahead, behind, fwdLeft, fwdRight, fwdHead]

end Steps

/-- A transition lengthens the left stack by at most one. -/
lemma length_fwdLeft_le (t : M.Transition) (L : List M.Letter) :
    (fwdLeft t L).length ≤ L.length + 1 := by
  obtain ⟨q', a', d⟩ := t
  cases d
  · simp only [fwdLeft, List.length_tail]
    omega
  · simp [fwdLeft]

/-- A transition lengthens the right stack by at most one. -/
lemma length_fwdRight_le (t : M.Transition) (R : List M.Letter) :
    (fwdRight t R).length ≤ R.length + 1 := by
  obtain ⟨q', a', d⟩ := t
  cases d
  · simp [fwdRight]
  · simp only [fwdRight, List.length_tail]
    omega

variable (M)

/-- The configuration of the machine with the head on the cell `h`, in the state `q`,
scanning `a`, with the letters of `L` to the left of the head (nearest first), the letters of
`R` to the right of the head (nearest first), and blanks elsewhere. -/
def zconf (h : ℤ) (q : M.State) (L : List M.Letter) (a : M.Letter) (R : List M.Letter) :
    M.Config where
  state := q
  head := h
  tape := fun i =>
    if i < h then L.getD (h - 1 - i).toNat M.blank
    else if i = h then a
    else R.getD (i - h - 1).toNat M.blank

variable {M}

/-- The state of `zconf`. -/
@[simp] lemma zconf_state (h : ℤ) (q : M.State) (L : List M.Letter) (a : M.Letter)
    (R : List M.Letter) : (zconf M h q L a R).state = q := rfl

/-- The scanned letter of `zconf`. -/
@[simp] lemma zconf_scanned (h : ℤ) (q : M.State) (L : List M.Letter) (a : M.Letter)
    (R : List M.Letter) : (zconf M h q L a R).scanned = a := by
  simp [zconf, ATM.Config.scanned]

/-- The change of the head position by a move. -/
def shift : Dir → ℤ
  | .left => -1
  | .right => 1

/-- Reading a list at position `0`, with a default, gives its head. -/
lemma getD_zero_eq {α : Type} (l : List α) (x : α) : l.getD 0 x = l.head?.getD x := by
  cases l <;> simp

/-- Reading a list at a position after `0`, with a default, reads its tail. -/
lemma getD_succ_eq {α : Type} (l : List α) (x : α) (n : ℕ) :
    l.getD (n + 1) x = l.tail.getD n x := by
  cases l <;> simp

/-- Two configurations with the same state, head position and tape letters are equal. -/
lemma config_ext {c c' : M.Config} (hs : c.state = c'.state) (hh : c.head = c'.head)
    (ht : ∀ i, c.tape i = c'.tape i) : c = c' := by
  obtain ⟨s, h, t⟩ := c
  obtain ⟨s', h', t'⟩ := c'
  simp only at hs hh ht
  subst hs hh
  have : t = t' := funext ht
  subst this
  rfl

section ZconfTape

variable (h : ℤ) (q : M.State) (L : List M.Letter) (a : M.Letter) (R : List M.Letter)

/-- The tape of `zconf` to the left of the head. -/
lemma zconf_tape_left (i : ℤ) (n : ℕ) (hi : i = h - 1 - n) :
    (zconf M h q L a R).tape i = L.getD n M.blank := by
  have e : (h - 1 - i).toNat = n := by omega
  simp only [zconf]
  rw [if_pos (by omega), e]

/-- The tape of `zconf` under the head. -/
lemma zconf_tape_head (i : ℤ) (hi : i = h) : (zconf M h q L a R).tape i = a := by
  simp only [zconf]
  rw [if_neg (by omega), if_pos hi]

/-- The tape of `zconf` to the right of the head. -/
lemma zconf_tape_right (i : ℤ) (n : ℕ) (hi : i = h + 1 + n) :
    (zconf M h q L a R).tape i = R.getD n M.blank := by
  have e : (i - h - 1).toNat = n := by omega
  simp only [zconf]
  rw [if_neg (by omega), if_neg (by omega), e]

/-- Applying a transition to `zconf` moves a letter between the two stacks. -/
lemma zconf_apply (t : M.Transition) :
    (zconf M h q L a R).apply t =
      zconf M (h + shift t.2.2) t.1 (fwdLeft t L) ((fwdHead t L R).getD M.blank)
        (fwdRight t R) := by
  obtain ⟨q', a', d⟩ := t
  cases d
  · refine config_ext rfl (by simp [ATM.Config.apply, zconf, shift]; omega) fun i => ?_
    change Function.update (zconf M h q L a R).tape h a' i =
      (zconf M (h + -1) q' L.tail (L.head?.getD M.blank) (a' :: R)).tape i
    rcases lt_trichotomy i h with hi | rfl | hi
    · rw [Function.update_of_ne (ne_of_lt hi)]
      by_cases hi' : i = h - 1
      · rw [zconf_tape_left h q L a R i 0 (by omega),
          zconf_tape_head (h + -1) q' L.tail _ (a' :: R) i (by omega), getD_zero_eq]
      · rw [zconf_tape_left h q L a R i ((h - 2 - i).toNat + 1) (by omega),
          zconf_tape_left (h + -1) q' L.tail _ (a' :: R) i (h - 2 - i).toNat (by omega),
          getD_succ_eq]
    · rw [Function.update_self,
        zconf_tape_right (i + -1) q' L.tail _ (a' :: R) i 0 (by omega)]
      rfl
    · rw [Function.update_of_ne (ne_of_gt hi),
        zconf_tape_right h q L a R i (i - h - 1).toNat (by omega),
        zconf_tape_right (h + -1) q' L.tail _ (a' :: R) i ((i - h - 1).toNat + 1) (by omega)]
      rfl
  · refine config_ext rfl (by simp [ATM.Config.apply, zconf, shift]) fun i => ?_
    change Function.update (zconf M h q L a R).tape h a' i =
      (zconf M (h + 1) q' (a' :: L) (R.head?.getD M.blank) R.tail).tape i
    rcases lt_trichotomy i h with hi | rfl | hi
    · rw [Function.update_of_ne (ne_of_lt hi),
        zconf_tape_left h q L a R i (h - 1 - i).toNat (by omega),
        zconf_tape_left (h + 1) q' (a' :: L) _ R.tail i ((h - 1 - i).toNat + 1) (by omega)]
      rfl
    · rw [Function.update_self,
        zconf_tape_left (i + 1) q' (a' :: L) _ R.tail i 0 (by omega)]
      rfl
    · rw [Function.update_of_ne (ne_of_gt hi)]
      by_cases hi' : i = h + 1
      · rw [zconf_tape_right h q L a R i 0 (by omega),
          zconf_tape_head (h + 1) q' (a' :: L) _ R.tail i (by omega), getD_zero_eq]
      · rw [zconf_tape_right h q L a R i ((i - h - 2).toNat + 1) (by omega),
          zconf_tape_right (h + 1) q' (a' :: L) _ R.tail i (i - h - 2).toNat (by omega),
          getD_succ_eq]

end ZconfTape

/-- The initial configuration on `u` has the head on cell `0`, scans the first letter of `u`
(a blank if `u` is empty), and has the rest of `u` to the right of the head. -/
lemma initial_eq_zconf (u : List M.Letter) :
    M.initial u = zconf M 0 M.init [] (u.head?.getD M.blank) u.tail := by
  refine config_ext rfl rfl fun i => ?_
  change (if 0 ≤ i then u.getD i.toNat M.blank else M.blank) = _
  rcases lt_trichotomy i 0 with hi | rfl | hi
  · rw [if_neg (by omega), zconf_tape_left 0 M.init [] _ u.tail i (-1 - i).toNat (by omega)]
    simp
  · rw [if_pos (le_refl _), zconf_tape_head 0 M.init [] _ u.tail 0 rfl]
    exact getD_zero_eq u M.blank
  · rw [if_pos (by omega), zconf_tape_right 0 M.init [] _ u.tail i (i - 1).toNat (by omega),
      ← getD_succ_eq]
    congr 1
    omega

/-- The value of a state from the values of its successors, visited in order: the visit
stops as soon as the accumulated value `acc` is the deciding value `stop`; otherwise the
value of the next successor replaces it. -/
def foldVal (stop : Bool) : Bool → List Bool → Bool
  | acc, [] => acc
  | acc, v :: vs => if acc = stop then acc else foldVal stop v vs

/-- Visiting with the deciding value true computes a disjunction. -/
lemma foldVal_true (acc : Bool) (vs : List Bool) :
    foldVal true acc vs = (acc || vs.any id) := by
  induction vs generalizing acc with
  | nil => simp [foldVal]
  | cons v vs ih => cases acc <;> simp [foldVal, ih]

/-- Visiting with the deciding value false computes a conjunction. -/
lemma foldVal_false (acc : Bool) (vs : List Bool) :
    foldVal false acc vs = (acc && vs.all id) := by
  induction vs generalizing acc with
  | nil => simp [foldVal]
  | cons v vs ih => cases acc <;> simp [foldVal, ih]

/-- The evaluation of a configuration with a halting state is the value of the state. -/
lemma evalC_halt {n : ℕ} {c : M.Config} {v : Bool}
    (h : haltValue (M.kind c.state) = some v) : evalC M n c = v := by
  cases n <;> cases hk : M.kind c.state <;> simp_all [evalC, haltValue]

/-- The evaluation to depth `0` of a configuration with a non-halting state is the neutral
value of the state. -/
lemma evalC_zero_open {c : M.Config} (h : haltValue (M.kind c.state) = none) :
    evalC M 0 c = !absorbing (M.kind c.state) := by
  cases hk : M.kind c.state <;> simp_all [evalC, haltValue, absorbing]

/-- The evaluation of a configuration with a non-halting state visits the successors in
the order of `transitions`. -/
lemma evalC_succ_open {n : ℕ} {c : M.Config} (h : haltValue (M.kind c.state) = none) :
    evalC M (n + 1) c = foldVal (absorbing (M.kind c.state)) (!absorbing (M.kind c.state))
      ((transitions M c.state c.scanned).map fun t => evalC M n (c.apply t)) := by
  cases hk : M.kind c.state <;>
    simp_all [evalC, haltValue, absorbing, foldVal_true, foldVal_false, List.any_map,
      List.all_map]

/-- The invariant of a run of the traversal: the input head stays on the cell `i`, the
traversal has not halted, and the three stacks have at most `l`, `r` and `p` symbols. -/
def Invariant (i l r p : ℕ) (d : Data Stk (StackSymbol M) (Ctl M)) : Prop :=
  d.inputHead = i ∧ d.state.mode ≠ .halt ∧ (d.store .left).length ≤ l ∧
    (d.store .right).length ≤ r ∧ (d.store .path).length ≤ p

/-- The invariant on `conf`. -/
lemma invariant_conf {i l r p : ℕ} {s : Ctl M} {L R : List M.Letter} {P : List (Frame M)} :
    Invariant i l r p (conf s i L R P) ↔
      s.mode ≠ .halt ∧ L.length ≤ l ∧ R.length ≤ r ∧ P.length ≤ p := by
  simp [Invariant]

/-- The invariant is monotone in the three bounds. -/
lemma Invariant.mono {i l r p l' r' p' : ℕ} {d : Data Stk (StackSymbol M) (Ctl M)}
    (h : Invariant i l r p d) (hl : l ≤ l') (hr : r ≤ r') (hp : p ≤ p') :
    Invariant i l' r' p' d :=
  ⟨h.1, h.2.1, h.2.2.1.trans hl, h.2.2.2.1.trans hr, h.2.2.2.2.trans hp⟩

section Runs

variable (w : Word) (i : ℕ)

/-- Visiting the successors of a configuration. Let `ts` be a final segment of the list of
transitions applicable in the state `q` reading `a`, and suppose that for every `t` in `ts`
the traversal, started on entering the successor by `t`, returns the value `ev t` to it,
with the path and the tape restored. Then the traversal, started on choosing among `ts`
with the accumulated value `b`, returns to the configuration the value that `foldVal`
computes from `b` and the values `ev t`. -/
lemma reach_choice (q : M.State) (a : M.Letter) (L R : List M.Letter) (P : List (Frame M))
    (l r p : ℕ) (ev : M.Transition → Bool)
    (hL : L.length ≤ l) (hR : R.length ≤ r) (hP : P.length ≤ p)
    (ts pre : List M.Transition) (hts : pre ++ ts = transitions M q a)
    (hsz : ts ≠ [] → L.length + 1 ≤ l ∧ R.length + 1 ≤ r ∧ P.length + 1 ≤ p)
    (H : ∀ t ∈ ts, Reach (eff w (body M)) (Invariant i l r p)
      (conf (ctlDown t.1 ((fwdHead t L R).getD M.blank)) i (fwdLeft t L) (fwdRight t R)
        ((q, a, t, (fwdHead t L R).isNone) :: P))
      (conf (ctlUp t.1 ((fwdHead t L R).getD M.blank) (ev t)) i (fwdLeft t L) (fwdRight t R)
        ((q, a, t, (fwdHead t L R).isNone) :: P)))
    (b : Bool) :
    Reach (eff w (body M)) (Invariant i l r p) (conf (ctlNext q a b ts.head?) i L R P)
      (conf (ctlUp q a (foldVal (absorbing (M.kind q)) b (ts.map ev))) i L R P) := by
  have hinv : ∀ (b : Bool) (cand : Option M.Transition),
      Invariant i l r p (conf (ctlNext q a b cand) i L R P) := fun b cand =>
    invariant_conf.mpr ⟨by simp [ctlNext], hL, hR, hP⟩
  induction ts generalizing pre b with
  | nil =>
    have h := Reach.single (step := eff w (body M)) (hinv b none)
    rw [step_next_return w i q a L R P b none (.inl rfl)] at h
    simpa [foldVal] using h
  | cons t ts ih =>
    by_cases hb : b = absorbing (M.kind q)
    · have h := Reach.single (step := eff w (body M)) (hinv b (some t))
      rw [step_next_return w i q a L R P b (some t) (.inr hb)] at h
      simpa [foldVal, hb] using h
    · obtain ⟨hl, hr, hp⟩ := hsz (by simp)
      have hnd : (pre ++ t :: ts).Nodup := hts ▸ nodup_transitions q a
      have htpre : t ∉ pre := by
        intro hmem
        have := (List.nodup_append.mp hnd).2.2 t hmem t (by simp)
        exact this rfl
      have hnext : nextAfter (transitions M q a) t = ts.head? := by
        rw [← hts]
        exact nextAfter_append pre ts t htpre
      have hup : Invariant i l r p
          (conf (ctlUp t.1 ((fwdHead t L R).getD M.blank) (ev t)) i (fwdLeft t L) (fwdRight t R)
            ((q, a, t, (fwdHead t L R).isNone) :: P)) := by
        refine invariant_conf.mpr ⟨by simp [ctlUp], ?_, ?_, ?_⟩
        · exact (length_fwdLeft_le t L).trans hl
        · exact (length_fwdRight_le t R).trans hr
        · simpa using hp
      have h₁ := H t (by simp)
      have h₂ := Reach.single (step := eff w (body M)) hup
      rw [step_up_undo w i q a L R P (ev t) t, hnext] at h₂
      have h₃ := ih (pre ++ [t]) (by simpa using hts) (fun _ => ⟨hl, hr, hp⟩)
        (fun t' ht' => H t' (by simp [ht'])) (ev t)
      have h₀ : Reach (eff w (body M)) (Invariant i l r p) (conf (ctlNext q a b (some t)) i L R P)
          (conf (ctlDown t.1 ((fwdHead t L R).getD M.blank)) i (fwdLeft t L) (fwdRight t R)
            ((q, a, t, (fwdHead t L R).isNone) :: P)) := by
        have h := Reach.single (step := eff w (body M)) (hinv b (some t))
        rwa [step_next_forward w i q a L R P b t hb] at h
      have h := ((h₀.trans h₁).trans h₂).trans h₃
      simpa [foldVal, hb] using h

/-- The traversal evaluates the computation tree. If all computation paths from the
configuration with the head on `h`, state `q`, scanned letter `a` and tape halves `L`, `R`
have at most `n` steps, then the traversal, started on entering this configuration with the
path `P`, returns the value `evalC M n` of the configuration, with the tape and the path
restored; on the way, each of the three stacks grows by at most `n`. -/
theorem reach_eval (n : ℕ) (h : ℤ) (q : M.State) (L : List M.Letter) (a : M.Letter)
    (R : List M.Letter) (P : List (Frame M)) (hb : Bounded M n (zconf M h q L a R)) :
    Reach (eff w (body M)) (Invariant i (L.length + n) (R.length + n) (P.length + n))
      (conf (ctlDown q a) i L R P)
      (conf (ctlUp q a (evalC M n (zconf M h q L a R))) i L R P) := by
  induction n generalizing h q L a R P with
  | zero =>
    have hinv : Invariant i (L.length + 0) (R.length + 0) (P.length + 0)
        (conf (ctlDown q a) i L R P) :=
      invariant_conf.mpr ⟨by simp [ctlDown], by omega, by omega, by omega⟩
    cases hv : haltValue (M.kind q) with
    | some v =>
      have hs := Reach.single (step := eff w (body M)) hinv
      rw [step_down_halt w i q a L R P hv] at hs
      rwa [evalC_halt (c := zconf M h q L a R) hv]
    | none =>
      have hs := Reach.single (step := eff w (body M)) hinv
      rw [step_down_open w i q a L R P hv] at hs
      have htr : transitions M q a = [] := by simpa using hb.transitions_eq_nil (by simpa using hv)
      have hc := reach_choice w i q a L R P (L.length + 0) (R.length + 0) (P.length + 0)
        (fun _ => false) (by omega) (by omega) (by omega) [] [] (by simp [htr])
        (fun hne => (hne rfl).elim) (fun t ht => by simp at ht) (!absorbing (M.kind q))
      rw [htr] at hs
      rw [evalC_zero_open (c := zconf M h q L a R) (by simpa using hv)]
      simpa [foldVal] using hs.trans hc
  | succ n ih =>
    have hinv : Invariant i (L.length + (n + 1)) (R.length + (n + 1)) (P.length + (n + 1))
        (conf (ctlDown q a) i L R P) :=
      invariant_conf.mpr ⟨by simp [ctlDown], by omega, by omega, by omega⟩
    cases hv : haltValue (M.kind q) with
    | some v =>
      have hs := Reach.single (step := eff w (body M)) hinv
      rw [step_down_halt w i q a L R P hv] at hs
      rwa [evalC_halt (c := zconf M h q L a R) hv]
    | none =>
      have hs := Reach.single (step := eff w (body M)) hinv
      rw [step_down_open w i q a L R P hv] at hs
      have hv' : haltValue (M.kind (zconf M h q L a R).state) = none := by simpa using hv
      have hc := reach_choice w i q a L R P (L.length + (n + 1)) (R.length + (n + 1))
        (P.length + (n + 1)) (fun t => evalC M n ((zconf M h q L a R).apply t))
        (by omega) (by omega) (by omega) (transitions M q a) [] (by simp)
        (fun _ => ⟨by omega, by omega, by omega⟩)
        (fun t ht => by
          have hstep : M.Step (zconf M h q L a R) ((zconf M h q L a R).apply t) :=
            (step_iff hv').mpr ⟨t, by simpa using ht, rfl⟩
          have hb' := hb.step hstep
          rw [zconf_apply] at hb' ⊢
          refine (ih _ _ _ _ _ _ hb').mono fun d hd => hd.mono ?_ ?_ ?_
          · have := length_fwdLeft_le t L
            omega
          · have := length_fwdRight_le t R
            omega
          · simp
            omega)
        (!absorbing (M.kind q))
      rw [evalC_succ_open hv']
      simpa using hs.trans hc

end Runs

end Lax238815Proofs.Alternation.TimeInSpace
