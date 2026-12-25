import Lax238815Proofs.Alternation.SpaceInTime.Program
import Lax238815Proofs.Alternation.SpaceInTime.Bounds
import Lax238815Proofs.Alternation.SpaceInTime.Layout.Loops

/-!
# The layout routine

From the region that holds the input between the two endmarker cells, the nested loops of the
layout routine deterministically reach the initialisation node with a region of
`regionLength p n` cells: the same cells followed by cells beyond the input, with all marks
cleared. The doubling loop doubles the region; the loop of level `j + 1` runs the loop of level
`j` once for each of the `n + 2` cells of the input; the loop of the highest level is repeated
`p.reps` times. So the region is doubled `p.reps * (n + 2) ^ p.deg` times.
-/

namespace Lax238815Proofs.Alternation.SpaceInTime

open Lax434930.SpaceMachines Lax434930.PolynomialTime

variable {p : Params}

/-- The layout routine deterministically turns the frame of the input `w` into the laid-out
region of `regionLength p |w|` cells, within `layoutBound p |w|` steps. -/
theorem layout_detReach (w : Word) :
    ∃ t ≤ layoutBound p w.length,
      (prog p).DetReach t (afterStart p) (frame p w) Node.initA
        (laidOut p w (regionLength p w.length)) := by
  by_cases h : 0 < p.reps
  · obtain ⟨t, ht, hr⟩ := reps_detReach (p.reps - 1) ⟨0, h⟩ (by simp only; omega) (frame p w)
      (cleanTo_frame _ w) (by simp) (by rw [inputCells_frame]; omega)
    have e : p.reps - 1 + 1 = p.reps := by omega
    rw [inputCells_frame, length_frame, e] at ht hr
    refine ⟨t, ?_, ?_⟩
    · have ht' : t ≤ 5 * (p.deg + 1) * regionLength p w.length ^ 2 :=
        le_trans (Nat.le_add_right _ _) ht
      refine ht'.trans ?_
      unfold layoutBound
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by norm_num))
    · have ha : afterStart p = Node.loopHead ⟨0, h⟩ (Fin.last p.deg) := by
        simp [afterStart, h]
      rw [ha]
      exact hr
  · have h0 : p.reps = 0 := by omega
    have ha : afterStart p = Node.initA := by
      simp [afterStart, h0]
    have hL : regionLength p w.length = w.length + 2 := by
      simp [regionLength, h0]
    rw [ha, hL, laidOut_self]
    exact ⟨0, Nat.zero_le _, .refl _ _⟩

end Lax238815Proofs.Alternation.SpaceInTime
