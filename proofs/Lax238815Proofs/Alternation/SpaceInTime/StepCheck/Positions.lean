import Lax238815Proofs.Alternation.SpaceInTime.StepCheck.WorkHead

/-!
# The step check, position by position

The step check relates two configuration tracks of `L` cells over an input track exactly when
the two tracks have the following description by positions: each track carries the mark of the
input head on exactly one cell and a control state on exactly one cell, the work symbols of the
two tracks agree away from the cell with the control state of the source, and some action of
`N` for the control state of the source, the input symbol at its mark and the work symbol under
its control state yields the control state of the target, the work symbol of the target at that
cell, and the two differences of positions, where a move that would leave the tape counts as no
move.
-/

namespace Lax238815Proofs.Alternation.SpaceInTime

open Lax434930.SpaceMachines Lax434930.PolynomialTime

variable {N : Machine}

/-- The content of the input track at the position `j` for the input `w`: the symbol at the
position `j` of the input tape if `j ≤ |w| + 1`, and nothing otherwise. -/
def inputAt (w : Word) (j : ℕ) : Option InputSymbol :=
  if j < w.length + 2 then some (readInput w j) else none

/-- The description by positions of two tracks `a` (source) and `b` (target) of `L` cells that
are related by a step, over the input track `I`. The mark of the input head is exactly on the
cell `P` of the source and exactly on the cell `P'` of the target, and the cell `P` holds the
input symbol `i`. The source has a control state exactly on the cell `H`, namely `q`, the target
exactly on the cell `H'`, namely `q'`, and the work symbols of the two tracks agree on the cells
other than `H`. Some action of `N` for `q`, `i` and the work symbol of the source on the cell
`H` leads to the state `q'`, writes the work symbol of the target on the cell `H`, and its two
moves, with a move off the tape replaced by no move, take `P` to `P'` and `H` to `H'`. -/
def StepPos (I : ℕ → Option InputSymbol) (a b : ℕ → Sym N) (L : ℕ) : Prop :=
  ∃ (P P' : ℕ) (i : InputSymbol) (H H' : ℕ) (q q' : N.Q) (act : Action N.Γ N.Q),
    (P < L ∧ P' < L ∧ (∀ j < L, (a j).inHead = decide (j = P)) ∧
      (∀ j < L, (b j).inHead = decide (j = P')) ∧ I P = some i) ∧
    (H < L ∧ H' < L ∧ (∀ j < L, (a j).head = if j = H then some q else none) ∧
      (∀ j < L, (b j).head = if j = H' then some q' else none) ∧
      (∀ j < L, j ≠ H → (a j).work = (b j).work)) ∧
    act ∈ N.transition q i (a H).work ∧ act.state = q' ∧ act.write = (b H).work ∧
    Moved (effI act.inputMove i) P P' ∧ Moved (effW act.workMove (decide (H = 0))) H H'

/-- On tracks of `L` cells that are given as functions of the position, the step check accepts
as a step exactly the tracks with the description by positions `StepPos`. -/
theorem succAccept_finalRun_iff [DecidableEq N.Γ] [DecidableEq N.Q]
    (I : ℕ → Option InputSymbol) (a b : ℕ → Sym N) (L : ℕ) :
    succAccept (finalRun ((List.range L).map I) ((List.range L).map a)
      ((List.range L).map b)) = true ↔ StepPos I a b L := by
  rw [succAccept_iff]
  simp only [finalRun_map_range, ihSeq_eq_done_iff, whSeq_eq_done_iff]
  constructor
  · rintro ⟨i, mi, q, g, g', q', mw, z, ⟨P, P', hP, hP', ha, hb, hI, hm⟩,
      ⟨H, H', hH, hH', hha, hhb, hw, rfl, rfl, rfl, hmw⟩, act, hact, hq, hg, rfl, rfl⟩
    exact ⟨P, P', i, H, H', q, q', act, ⟨hP, hP', ha, hb, hI⟩, ⟨hH, hH', hha, hhb, hw⟩,
      hact, hq, hg, hm, hmw⟩
  · rintro ⟨P, P', i, H, H', q, q', act, ⟨hP, hP', ha, hb, hI⟩, ⟨hH, hH', hha, hhb, hw⟩,
      hact, hq, hg, hm, hmw⟩
    exact ⟨i, _, q, _, _, q', _, _, ⟨P, P', hP, hP', ha, hb, hI, hm⟩,
      ⟨H, H', hH, hH', hha, hhb, hw, rfl, rfl, rfl, hmw⟩, act, hact, hq, hg, rfl, rfl⟩

/-- The step relation over the input track of the input `w` holds between two tracks exactly
when both have `L` cells and, read as functions of the position, they have the description by
positions `StepPos`. -/
theorem stepRel_inputTrack_iff [DecidableEq N.Γ] [DecidableEq N.Q] (w : Word) (L : ℕ)
    (A B : List (Sym N)) :
    stepRel (inputTrack w L) A B ↔ A.length = L ∧ B.length = L ∧
      StepPos (inputAt w) (fun j => A.getD j (Sym.blank N)) (fun j => B.getD j (Sym.blank N))
        L := by
  rw [stepRel, length_inputTrack]
  refine and_congr_right fun hA => and_congr_right fun hB => ?_
  rw [← succAccept_finalRun_iff, ← hA, ← eq_map_range_getD, hA, ← hB, ← eq_map_range_getD, hB]
  rfl

end Lax238815Proofs.Alternation.SpaceInTime
