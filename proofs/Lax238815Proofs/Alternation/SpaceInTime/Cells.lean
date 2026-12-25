import Lax238815.DecisionProblems
import Lax238815Proofs.Alternation.SpaceInTime.SweepProgram

/-!
# The cells of the simulating machine

The alternating machine that simulates a space-bounded machine `N` keeps a region of cells with
several tracks. The *input track* holds the input of `N` between its two endmarkers, one symbol
per cell, in the cells that correspond to the positions of the input head of `N`. Three
*configuration tracks* `a`, `b`, `g` each hold a configuration of `N`: the work symbol of every
work cell, the control state in the cell under the work head, and a mark in the cell that
corresponds to the position of the input head. A *counter track* holds a digit in every cell;
the value of the counter is the sum of the digits. Finally there is one track of marks for
every loop of the routine that lays out the region.
-/

namespace Lax238815Proofs.Alternation.SpaceInTime

open Lax434930.SpaceMachines Lax434930.PolynomialTime

/-- A symbol of a configuration track: the work symbol of the cell, the control state if the
work head is on the cell, and whether the input head is at the position of the cell. -/
structure Sym (N : Machine) where
  /-- The work symbol. -/
  work : N.Γ
  /-- The control state, if the work head is on this cell. -/
  head : Option N.Q
  /-- Whether the input head is at the position of this cell. -/
  inHead : Bool

namespace Sym

variable {N : Machine}

/-- A track symbol as a triple. -/
def equiv (N : Machine) : Sym N ≃ N.Γ × Option N.Q × Bool where
  toFun s := (s.work, s.head, s.inHead)
  invFun t := ⟨t.1, t.2.1, t.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- There are finitely many track symbols. -/
instance : Fintype (Sym N) := Fintype.ofEquiv _ (equiv N).symm

/-- Equality of track symbols is decidable. -/
instance [DecidableEq N.Γ] [DecidableEq N.Q] : DecidableEq (Sym N) := (equiv N).decidableEq

/-- The symbol of a blank work cell without any head. -/
def blank (N : Machine) : Sym N := ⟨N.blank, none, false⟩

end Sym

/-- The symbols of the initial configuration of `N`: on the first cell the blank work symbol,
the start state and the mark of the input head; on the other cells the blank work symbol. -/
def initSym (N : Machine) (first : Bool) : Sym N :=
  if first then ⟨N.blank, some N.start, true⟩ else Sym.blank N

/-- The parameters of the simulation: the space-bounded machine `N`; a list of all track
symbols; the answers for the inputs of length at most one; the largest digit of the counter
track; and the number of repetitions and the nesting depth of the routine that lays out the
region. -/
structure Params where
  /-- The simulated machine. -/
  N : Machine
  [decΓ : DecidableEq N.Γ]
  [decQ : DecidableEq N.Q]
  /-- A list of all track symbols, from which the existential sweeps choose. -/
  syms : List (Sym N)
  /-- The list contains every track symbol. -/
  mem_syms : ∀ s : Sym N, s ∈ syms
  /-- The answers for the inputs of length at most one; the program reads only `short []`,
  `short [false]` and `short [true]`. -/
  short : List Bool → Bool
  /-- The largest digit of the counter track. -/
  digit : ℕ
  /-- The number of repetitions of the outermost loop of the layout routine. -/
  reps : ℕ
  /-- The nesting depth of the loops of the layout routine over the input cells. -/
  deg : ℕ

attribute [instance] Params.decΓ Params.decQ

/-- A cell of the region: the input track, the three configuration tracks, the digit of the
counter track, and the marks of the loops of the layout routine. -/
structure Cell (p : Params) where
  /-- The input track: a symbol of the input tape of `N`, or nothing beyond the input. -/
  inp : Option InputSymbol
  /-- The configuration track `a`: the source configuration. -/
  a : Sym p.N
  /-- The configuration track `b`: the target configuration. -/
  b : Sym p.N
  /-- The configuration track `g`: the guessed middle configuration. -/
  g : Sym p.N
  /-- The digit of the counter track. -/
  ctr : Fin (p.digit + 1)
  /-- The marks of the loops of the layout routine. -/
  mark : Fin (p.deg + 1) → Bool

namespace Cell

variable {p : Params}

/-- A cell as a tuple. -/
def equiv (p : Params) : Cell p ≃
    Option InputSymbol × Sym p.N × Sym p.N × Sym p.N × Fin (p.digit + 1) ×
      (Fin (p.deg + 1) → Bool) where
  toFun c := (c.inp, c.a, c.b, c.g, c.ctr, c.mark)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- There are finitely many cells. -/
instance : Fintype (Cell p) := Fintype.ofEquiv _ (equiv p).symm

/-- Equality of cells is decidable, track by track. -/
instance : DecidableEq (Cell p) := fun c c' =>
  decidable_of_iff (c.inp = c'.inp ∧ c.a = c'.a ∧ c.b = c'.b ∧ c.g = c'.g ∧ c.ctr = c'.ctr ∧
    c.mark = c'.mark) (by cases c; cases c'; simp)

/-- The cell with the given content of the input track and all other tracks empty: blank work
symbols, no heads, digit zero, no marks. -/
def base (p : Params) (i : Option InputSymbol) : Cell p :=
  ⟨i, Sym.blank p.N, Sym.blank p.N, Sym.blank p.N, 0, fun _ => false⟩

/-- The cell in which the alternating machine receives the input bit `v`. -/
def bit (p : Params) (v : Bool) : Cell p := base p (some (.bit v))

/-- The cell of the left endmarker of the input of `N`. -/
def leftEnd (p : Params) : Cell p := base p (some .leftEnd)

/-- The cell of the right endmarker of the input of `N`. -/
def rightEnd (p : Params) : Cell p := base p (some .rightEnd)

/-- A cell beyond the input. -/
def pad (p : Params) : Cell p := base p none

/-- A cell beyond the input that carries the mark of the innermost loop of the layout routine;
the routine adds such cells. -/
def padMarked (p : Params) : Cell p :=
  { pad p with mark := fun j => decide (j = 0) }

/-- Different input bits have different cells. -/
theorem bit_injective (p : Params) : Function.Injective (bit p) := by
  intro v v' h
  simpa [bit, base] using congrArg Cell.inp h

end Cell

variable {p : Params}

/-- The region that holds the input `w` of `N` between the two endmarker cells. -/
def frame (p : Params) (w : Word) : List (Cell p) :=
  Cell.leftEnd p :: (w.map (Cell.bit p) ++ [Cell.rightEnd p])

/-- The region of `L` cells that holds the input `w` between the two endmarker cells, followed
by cells beyond the input, with all other tracks empty. It is meant for `L ≥ |w| + 2`. -/
def laidOut (p : Params) (w : Word) (L : ℕ) : List (Cell p) :=
  frame p w ++ List.replicate (L - (w.length + 2)) (Cell.pad p)

/-- The number of cells that the layout routine produces on inputs of length `n`. -/
def regionLength (p : Params) (n : ℕ) : ℕ :=
  (n + 2) * 2 ^ (p.reps * (n + 2) ^ p.deg)

/-- The input track of a region. -/
def inpT (x : List (Cell p)) : List (Option InputSymbol) := x.map (·.inp)

/-- The configuration track `a` of a region. -/
def aT (x : List (Cell p)) : List (Sym p.N) := x.map (·.a)

/-- The configuration track `b` of a region. -/
def bT (x : List (Cell p)) : List (Sym p.N) := x.map (·.b)

/-- The value of the counter track of a region: the sum of its digits. -/
def ctrSum (x : List (Cell p)) : ℕ := (x.map (·.ctr.val)).sum

/-- The region `x` with the track `b` replaced by the list `B`, cell by cell. -/
def setB (x : List (Cell p)) (B : List (Sym p.N)) : List (Cell p) :=
  List.zipWith (fun c s => { c with b := s }) x B

/-- The region `x` with the track `g` replaced by the list `G`, cell by cell. -/
def setG (x : List (Cell p)) (G : List (Sym p.N)) : List (Cell p) :=
  List.zipWith (fun c s => { c with g := s }) x G

/-- The framed input has two cells more than the input. -/
@[simp] theorem length_frame (w : Word) : (frame p w).length = w.length + 2 := by
  simp [frame]

/-- The laid-out region of `L` cells has `L` cells, if `L` is at least the length of the framed
input. -/
@[simp] theorem length_laidOut (w : Word) (L : ℕ) (hL : w.length + 2 ≤ L) :
    (laidOut p w L).length = L := by
  simp [laidOut]
  omega

/-- The laid-out region without cells beyond the input is the framed input. -/
theorem laidOut_self (w : Word) : laidOut p w (w.length + 2) = frame p w := by
  simp [laidOut]

end Lax238815Proofs.Alternation.SpaceInTime
