import Lax238815Proofs.Alternation.SpaceInTime.Encoding

/-!
# The step check, cell by cell

The step check of `Checks` is a fold over the cells of a region. This file describes the fold by
the sequence of the states that its two automata reach after the first `k` cells, for tracks
that are given as functions of the position. The automaton for the input head reads the input
track and the two marks of the input head; the automaton for the work head reads the two
configuration tracks and is told whether the cell is the first one. Every track of `L` cells
arises from a function of the position, so nothing is lost.

The file also spells out when the final state of the step check is accepted.
-/

namespace Lax238815Proofs.Alternation.SpaceInTime

open Lax434930.SpaceMachines Lax434930.PolynomialTime

variable {N : Machine}

/-- The state of the automaton for the input head after the cells `0, …, k - 1`, where the cell
`j` has the content `I j` on the input track and the marks `ma j` of the source and `mb j` of
the target. -/
def ihSeq (I : ℕ → Option InputSymbol) (ma mb : ℕ → Bool) : ℕ → IHState
  | 0 => .start
  | k + 1 => ihStep (ihSeq I ma mb k) (I k) (ma k) (mb k)

/-- The state of the automaton for the work head after the cells `0, …, k - 1`, where the cell
`j` has the symbol `a j` on the track of the source and `b j` on the track of the target. -/
def whSeq [DecidableEq N.Γ] (a b : ℕ → Sym N) : ℕ → WHState N
  | 0 => .start
  | k + 1 => whStep (whSeq a b k) (decide (k = 0)) (a k) (b k)

/-- After the step check has read the cells `0, …, L - 1`, its flag for the first cell is set
exactly if `L = 0`, and its two automata are in the states `ihSeq … L` and `whSeq … L`. -/
theorem foldl_finalStep_range [DecidableEq N.Γ] [DecidableEq N.Q]
    (I : ℕ → Option InputSymbol) (a b : ℕ → Sym N) (L : ℕ) :
    (((List.range L).map fun j => (I j, a j, b j)).foldl
        (fun s t => finalStep s t.1 t.2.1 t.2.2) finalInit).2 =
      (decide (L = 0), ihSeq I (fun j => (a j).inHead) (fun j => (b j).inHead) L,
        whSeq a b L) := by
  induction L with
  | zero => rfl
  | succ L ih =>
    rw [List.range_succ, List.map_append, List.foldl_append]
    generalize List.foldl _ finalInit _ = s at ih ⊢
    obtain ⟨e, f, si, sw⟩ := s
    simp only [Prod.mk.injEq] at ih
    obtain ⟨rfl, rfl, rfl⟩ := ih
    simp [finalStep, ihSeq, whSeq]

/-- The final state of the step check on three tracks of `L` cells that are given as functions
of the position: the flag for the first cell is set exactly if `L = 0`, and the two automata are
in the states `ihSeq … L` and `whSeq … L`. -/
theorem finalRun_map_range [DecidableEq N.Γ] [DecidableEq N.Q] (I : ℕ → Option InputSymbol)
    (a b : ℕ → Sym N) (L : ℕ) :
    (finalRun ((List.range L).map I) ((List.range L).map a) ((List.range L).map b)).2 =
      (decide (L = 0), ihSeq I (fun j => (a j).inHead) (fun j => (b j).inHead) L,
        whSeq a b L) := by
  rw [finalRun, List.zip_map', List.zip_map', foldl_finalStep_range]

/-- A list is the list of the values, at the positions below its length, of the function that
reads the list at a position and returns `d` beyond its end. -/
theorem eq_map_range_getD {α : Type} (A : List α) (d : α) :
    A = (List.range A.length).map fun j => A.getD j d := by
  refine List.ext_getElem (by simp) fun j h1 h2 => ?_
  simp [h1]

/-- A final state of the step check is accepted as a step exactly when both automata have seen
both heads and some action of `N` for the observed control state, input symbol and work symbol
yields the observed new state, written symbol and moves of the two heads. -/
theorem succAccept_iff [DecidableEq N.Γ] [DecidableEq N.Q] (s : FinalState N) :
    succAccept s = true ↔
      ∃ (i : InputSymbol) (mi : Move) (q : N.Q) (g g' : N.Γ) (q' : N.Q) (mw : Move) (z : Bool),
        s.2.2.1 = .done i mi ∧ s.2.2.2 = .done q g g' q' mw z ∧
        ∃ act ∈ N.transition q i g, act.state = q' ∧ act.write = g' ∧
          effI act.inputMove i = mi ∧ effW act.workMove z = mw := by
  unfold succAccept
  split
  · next i mi q g g' q' mw z h1 h2 =>
    simp only [decide_eq_true_eq, h1, h2]
    constructor
    · intro h
      exact ⟨i, mi, q, g, g', q', mw, z, rfl, rfl, h⟩
    · rintro ⟨i, mi, q, g, g', q', mw, z, h3, h4, h⟩
      cases h3
      cases h4
      exact h
  · next h =>
    simp only [Bool.false_eq_true, false_iff]
    rintro ⟨i, mi, q, g, g', q', mw, z, h1, h2, -⟩
    exact h _ _ _ _ _ _ _ _ h1 h2

end Lax238815Proofs.Alternation.SpaceInTime
