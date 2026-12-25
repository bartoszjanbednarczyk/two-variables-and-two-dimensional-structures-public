import Lax238815Proofs.Alternation.SpaceInTime.Checks

/-!
# The sweep program that simulates a space-bounded machine

The program has four phases.

* *Start.* One sweep reads the input. Inputs of length at most one are answered from a table;
  an input that contains a cell other than the two bit cells is rejected; otherwise the two
  endmarker cells are added to the region.
* *Layout.* Nested loops enlarge the region. The innermost loop doubles the region: it marks
  the unmarked cells one by one and adds a marked cell for each. Every further loop runs the
  loop below it once for every cell of the input. The outermost loop is repeated a fixed number
  of times.
* *Initialisation.* One sweep writes the initial configuration of `N` on the track `a` and
  fills the counter; an existential sweep guesses a configuration on the track `b`; one sweep
  checks that it is terminal and accepting.
* *Midpoint recursion.* While the counter is positive: one sweep decrements it; an existential
  sweep guesses a configuration on the track `g`; a universal choice keeps either the pair
  `a`, `g` or the pair `g`, `b`. When the counter is zero, one sweep checks that the track `b`
  equals the track `a` or is a successor of it.
-/

namespace Lax238815Proofs.Alternation.SpaceInTime

open Lax434930.SpaceMachines Lax434930.PolynomialTime

/-- The nodes of the program. The loops of the layout routine are indexed by the repetition
`r` of the outermost loop and the level `j`; level `0` is the doubling loop. -/
inductive Node (p : Params) : Type
  | start
  | loopHead (r : Fin p.reps) (j : Fin (p.deg + 1))
  | loopClear (r : Fin p.reps) (j : Fin (p.deg + 1))
  | initA
  | guessB
  | checkB
  | dec
  | guessG
  | branch
  | copyB
  | copyA
  | final
  deriving Fintype

variable {p : Params}

/-- The outcome that accepts or rejects according to a Boolean. -/
def verdict (v : Bool) : Outcome (Node p) (Cell p) :=
  if v then .accept else .reject

/-! ### Start -/

/-- The states of the first sweep: no cell read; one bit cell read; at least two bit cells
read; a cell read that is not a bit cell. -/
inductive StartState : Type
  | empty
  | one (v : Bool)
  | many
  | bad
  deriving Fintype

/-- One step of the first sweep: it leaves the cell unchanged and records what was read. -/
def startStep (s : StartState) (c : Cell p) : StartState × Cell p :=
  match s with
  | .bad => (.bad, c)
  | .empty =>
    if c = Cell.bit p false then (.one false, c)
    else if c = Cell.bit p true then (.one true, c)
    else (.bad, c)
  | _ => if c = Cell.bit p false ∨ c = Cell.bit p true then (.many, c) else (.bad, c)

/-- The node that follows the start node on inputs of length at least two: the first loop of
the layout routine, or the initialisation if the routine has no repetition. -/
def afterStart (p : Params) : Node p :=
  if h : 0 < p.reps then .loopHead ⟨0, h⟩ (Fin.last _) else .initA

/-- The outcomes of the first sweep. -/
def startNext : StartState → List (Outcome (Node p) (Cell p))
  | .empty => [verdict (p.short [])]
  | .one v => [verdict (p.short [v])]
  | .many => [.goto (afterStart p) (some (Cell.rightEnd p)) (some (Cell.leftEnd p))]
  | .bad => [.reject]

/-! ### Layout -/

/-- The cell `c` with the mark of the loop `j` set to `v`. -/
def setMark (c : Cell p) (j : Fin (p.deg + 1)) (v : Bool) : Cell p :=
  { c with mark := Function.update c.mark j v }

/-- The cells over which the loop `j` runs and which it has not marked yet: all unmarked cells
for the doubling loop, the unmarked cells of the input for the other loops. -/
def eligible (j : Fin (p.deg + 1)) (c : Cell p) : Bool :=
  !c.mark j && (decide (j.val = 0) || c.inp.isSome)

/-- One step of the head of the loop `j`: it marks the first eligible cell. The state tells
whether a cell has been marked. -/
def headStep (j : Fin (p.deg + 1)) (found : Bool) (c : Cell p) : Bool × Cell p :=
  if !found && eligible j c then (true, setMark c j true) else (found, c)

/-- The outcomes of the head of the loop `j`. If a cell was marked, the doubling loop adds a
marked cell and repeats, and any other loop enters the loop below it. Otherwise the marks of
the loop are cleared. -/
def headNext (r : Fin p.reps) (j : Fin (p.deg + 1)) : Bool → List (Outcome (Node p) (Cell p))
  | true =>
    if j.val = 0 then [.goto (.loopHead r j) (some (Cell.padMarked p)) none]
    else [.goto (.loopHead r ⟨j.val - 1, by omega⟩) none none]
  | false => [.goto (.loopClear r j) none none]

/-- The outcome after the marks of the loop `j` have been cleared: back to the head of the loop
above it; after the outermost loop, on to its next repetition or to the initialisation. -/
def clearNext (r : Fin p.reps) (j : Fin (p.deg + 1)) : List (Outcome (Node p) (Cell p)) :=
  if h : j.val + 1 < p.deg + 1 then [.goto (.loopHead r ⟨j.val + 1, h⟩) none none]
  else if h' : r.val + 1 < p.reps then [.goto (.loopHead ⟨r.val + 1, h'⟩ (Fin.last _)) none none]
  else [.goto .initA none none]

/-! ### Initialisation and the midpoint recursion -/

/-- One step of the sweep that writes the initial configuration on the track `a` and fills
the counter. The state tells whether the cell is the first. -/
def initStep (first : Bool) (c : Cell p) : Bool × Cell p :=
  (false, { c with a := initSym p.N first, ctr := Fin.last _ })

/-- One step of the sweep that decrements the counter: it lowers the first positive digit.
The state tells whether a digit has been lowered. -/
def decStep (found : Bool) (c : Cell p) : Bool × Cell p :=
  if !found && decide (c.ctr.val ≠ 0) then
    (true, { c with ctr := ⟨c.ctr.val - 1, by have := c.ctr.isLt; omega⟩ })
  else (found, c)

/-- The transducer of every node. -/
@[reducible] def trans (p : Params) : Node p → Transducer (Cell p)
  | .start => .mealy StartState.empty startStep
  | .loopHead _ j => .mealy false (headStep j)
  | .loopClear _ j => .mealy () fun _ c => ((), setMark c j false)
  | .initA => .mealy true initStep
  | .guessB => .guess p.syms fun c s => { c with b := s }
  | .checkB => .mealy termInit fun s c => (termStep s c.inp c.b, c)
  | .dec => .mealy false decStep
  | .guessG => .guess p.syms fun c s => { c with g := s }
  | .branch => .mealy () fun _ c => ((), c)
  | .copyB => .mealy () fun _ c => ((), { c with b := c.g })
  | .copyA => .mealy () fun _ c => ((), { c with a := c.g })
  | .final => .mealy finalInit fun s c => (finalStep s c.inp c.a c.b, c)

/-- The outcomes of every node. -/
def next (p : Params) : (k : Node p) → (trans p k).S → List (Outcome (Node p) (Cell p))
  | .start => startNext
  | .loopHead r j => headNext r j
  | .loopClear r j => fun _ => clearNext r j
  | .initA => fun _ => [.goto .guessB none none]
  | .guessB => fun _ => [.goto .checkB none none]
  | .checkB => fun s => if termAccept s then [.goto .dec none none] else [.reject]
  | .dec => fun (found : Bool) =>
    if found then [.goto .guessG none none] else [.goto .final none none]
  | .guessG => fun _ => [.goto .branch none none]
  | .branch => fun _ => [.goto .copyB none none, .goto .copyA none none]
  | .copyB => fun _ => [.goto .dec none none]
  | .copyA => fun _ => [.goto .dec none none]
  | .final => fun s => [verdict (finalOK s)]

/-- The sweep program that simulates `N`. Only the node that chooses between the two halves of
a path is universal. -/
abbrev prog (p : Params) : SweepProgram where
  Cell := Cell p
  Node := Node p
  universal
    | .branch => true
    | _ => false
  trans := trans p
  next := next p
  start := .start

end Lax238815Proofs.Alternation.SpaceInTime
