import Lax238815.BoundedTiling
import Lax238815Proofs.TimeToTiling.Position
import Lax238815Proofs.TimeToTiling.Runs

/-!
# The tiling system of a machine

For a machine with a read-only input tape and one work tape we define a tiling system whose
tilings are meant to describe the runs of the machine on an input word `w`. The instance for
`w` is the word itself between the two endmarkers (`mark`). The bottom row of a tiling with
the initial condition `mark w` holds the input between its endmarkers, followed by right
endmarkers, one symbol on every column. The row `j + 1` is meant to hold the configuration
after `j` steps: the column `i` carries the `i`-th symbol of the input tape and of the work
tape, and its position relative to each of the two heads. The two heads may be far apart, so
every tile of a row also carries the data on which the step of the row depends: the state,
the two scanned symbols and the chosen action. The horizontal constraints keep these data
constant along the row, and the tiles on the columns of the heads check the scanned symbols.
A row without an action stands for a halted accepting configuration and is repeated in the
rows above it.

This module only defines the tiling system. That an accepting run gives a tiling is proved
in `Lax238815Proofs.TimeToTiling.Complete`, and that a tiling of a large enough grid with
the initial condition `mark w` gives an accepting run is proved in
`Lax238815Proofs.TimeToTiling.Sound`, each with its hypotheses.
-/

namespace Lax238815Proofs.TimeToTiling

open Lax434930.PolynomialTime Lax434930.SpaceMachines Lax238815.BoundedTiling

/-- A tile of a row that holds a configuration. -/
@[ext]
structure RunTile (Γ Q : Type) where
  /-- The input symbol on the column. -/
  inp : InputSymbol
  /-- The work symbol on the column. -/
  sym : Γ
  /-- The position of the column relative to the work head. -/
  wpos : Pos
  /-- The position of the column relative to the input head. -/
  ipos : Pos
  /-- The state of the configuration. -/
  st : Q
  /-- The input symbol scanned in the configuration. -/
  seenIn : InputSymbol
  /-- The work symbol scanned in the configuration. -/
  seenWork : Γ
  /-- The action taken in the configuration, or `none` if the run has halted; the condition
  `Ok` allows `none` only in an accepting state for which no action is available. -/
  act : Option (Action Γ Q)

/-- The tiles: the input symbols, for the bottom row, and the tiles of configurations. -/
inductive Tile (Γ Q : Type)
  /-- An input symbol, for the bottom row. -/
  | init (a : InputSymbol)
  /-- A tile of a row that holds a configuration. -/
  | run (r : RunTile Γ Q)

/-- Finitely many work symbols and states give finitely many actions. -/
instance (Γ Q : Type) [Finite Γ] [Finite Q] : Finite (Action Γ Q) :=
  Finite.of_injective (fun a : Action Γ Q => (a.state, a.write, a.inputMove, a.workMove)) (by
    rintro ⟨⟩ ⟨⟩ h
    simp_all)

/-- Finitely many work symbols and states give finitely many tiles of configurations. -/
instance (Γ Q : Type) [Finite Γ] [Finite Q] : Finite (RunTile Γ Q) :=
  Finite.of_injective
    (fun r : RunTile Γ Q => (r.inp, r.sym, r.wpos, r.ipos, r.st, r.seenIn, r.seenWork, r.act))
    (by
      rintro ⟨⟩ ⟨⟩ h
      simp_all)

/-- Finitely many work symbols and states give finitely many tiles. -/
instance (Γ Q : Type) [Finite Γ] [Finite Q] : Finite (Tile Γ Q) :=
  Finite.of_injective
    (fun t : Tile Γ Q => match t with
      | .init a => ((some a, none) : Option InputSymbol × Option (RunTile Γ Q))
      | .run r => (none, some r))
    (by
      rintro (a | r) (b | s) h <;> simp_all)

variable (M : Machine)

/-- The local condition on a tile of a configuration: on the column of a head the scanned
symbol is the symbol of the column, the action is one of the actions available for the state
and the scanned symbols, and there is no action only if none is available and the state is
accepting. -/
def Ok (r : RunTile M.Γ M.Q) : Prop :=
  (r.ipos = .here → r.seenIn = r.inp) ∧ (r.wpos = .here → r.seenWork = r.sym) ∧
    (∀ a, r.act = some a → a ∈ M.transition r.st r.seenIn r.seenWork) ∧
    (r.act = none → M.transition r.st r.seenIn r.seenWork = ∅ ∧ M.accept r.st = true)

/-- The horizontal constraint on two tiles of a configuration: both satisfy the local
condition, they agree on the data of the step, and their positions are adjacent. -/
def HRun (c d : RunTile M.Γ M.Q) : Prop :=
  Ok M c ∧ Ok M d ∧ d.st = c.st ∧ d.seenIn = c.seenIn ∧ d.seenWork = c.seenWork ∧
    d.act = c.act ∧ c.wpos.Adj d.wpos ∧ c.ipos.Adj d.ipos

/-- The vertical constraint from an input symbol to a tile of the initial configuration. -/
def VInit (a : InputSymbol) (d : RunTile M.Γ M.Q) : Prop :=
  d.inp = a ∧ d.sym = M.blank ∧ d.st = M.start ∧
    (a = .leftEnd → d.wpos = .here ∧ d.ipos = .here) ∧
    (a ≠ .leftEnd → d.wpos = .after ∧ d.ipos = .after)

/-- The vertical constraint on two tiles of configurations: a halted tile is repeated, and
otherwise the upper tile results from the lower one by the action of the lower one. -/
def VRun (c d : RunTile M.Γ M.Q) : Prop :=
  match c.act with
  | none => d = c
  | some a =>
    d.inp = c.inp ∧ d.st = a.state ∧ (c.wpos = .here → d.sym = a.write) ∧
      (c.wpos ≠ .here → d.sym = c.sym) ∧
      Pos.Next a.workMove (c.inp = .leftEnd) c.wpos d.wpos ∧
      Pos.Next (effMove a.inputMove c.seenIn) False c.ipos d.ipos

/-- The horizontal constraints: between input symbols, after the right endmarker only the
right endmarker; between tiles of configurations, `HRun`; an input symbol is never next to a
tile of a configuration. -/
def H : Tile M.Γ M.Q → Tile M.Γ M.Q → Prop
  | .init a, .init b => a = .rightEnd → b = .rightEnd
  | .run c, .run d => HRun M c d
  | _, _ => False

/-- The vertical constraints: above an input symbol, a tile of a configuration subject to
`VInit`; above a tile of a configuration, a tile of a configuration subject to `VRun`; an
input symbol is never above another tile. -/
def V : Tile M.Γ M.Q → Tile M.Γ M.Q → Prop
  | .init a, .run d => VInit M a d
  | .run c, .run d => VRun M c d
  | _, _ => False

/-- The tiling system of the machine `M`. -/
def system : TilingSystem (Tile M.Γ M.Q) := ⟨H M, V M⟩

variable {M}

/-- The horizontal constraint on two input symbols: after the right endmarker comes the
right endmarker. -/
theorem H_init_init (a b : InputSymbol) :
    H M (.init a) (.init b) ↔ (a = .rightEnd → b = .rightEnd) := Iff.rfl

/-- A tile of a configuration never follows an input symbol in a row. -/
theorem H_init_run (a : InputSymbol) (d : RunTile M.Γ M.Q) :
    ¬H M (.init a) (.run d) := id

/-- An input symbol is never above another tile. -/
theorem V_init (t : Tile M.Γ M.Q) (b : InputSymbol) : ¬V M t (.init b) := by
  cases t <;> exact id

/-- The tile on the column `i` of the row of the configuration `c` on the input `w`, with
the given scanned symbols and action. -/
def rowTile (w : Word) (c : M.Config) (si : InputSymbol) (sw : M.Γ)
    (act : Option (Action M.Γ M.Q)) (i : ℕ) : RunTile M.Γ M.Q where
  inp := readInput w i
  sym := c.tape i
  wpos := pos i c.workHead
  ipos := pos i c.inputHead
  st := c.state
  seenIn := si
  seenWork := sw
  act := act

/-- The instance for the input `w`: the word between the two endmarkers. -/
def mark (Γ Q : Type) (w : Word) : List (Tile Γ Q) :=
  .init .leftEnd :: (w.map (fun b => .init (.bit b)) ++ [.init .rightEnd])

/-- The instance has two letters more than the input. -/
@[simp] theorem mark_length (Γ Q : Type) (w : Word) : (mark Γ Q w).length = w.length + 2 := by
  simp [mark]

/-- The `i`-th letter of the instance is the `i`-th symbol of the input tape. -/
theorem mark_getElem (Γ Q : Type) (w : Word) (i : ℕ) (h : i < (mark Γ Q w).length) :
    (mark Γ Q w)[i] = .init (readInput w i) := by
  cases i with
  | zero => rfl
  | succ i =>
    simp only [mark, List.getElem_cons_succ, List.getElem_append, List.length_map]
    split_ifs with hi
    · rw [List.getElem_map, readInput_succ hi]
    · have h1 : w.length + 1 ≤ i + 1 := by omega
      simp [readInput_eq_rightEnd.2 h1]

end Lax238815Proofs.TimeToTiling
