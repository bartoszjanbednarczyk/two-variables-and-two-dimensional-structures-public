import Lax238815Proofs.Alternation.SpaceInTime.Layout.Marks

/-!
# The round trips of the nodes of the layout routine

Every node of the layout routine makes a deterministic round trip. The head of a loop marks the
first eligible cell; if there was one, the doubling loop adds a marked cell and repeats, and
any other loop enters the loop below it; if there was none, the marks of the loop are cleared
and the program continues with the node `clearTarget`.
-/

namespace Lax238815Proofs.Alternation.SpaceInTime

open Lax434930.SpaceMachines Lax434930.PolynomialTime

variable {p : Params}

/-- The node entered after the marks of the loop `j` have been cleared in the repetition `r`:
the head of the loop above `j`; after the outermost loop, the head of its next repetition or
the initialisation. -/
def clearTarget (r : Fin p.reps) (j : Fin (p.deg + 1)) : Node p :=
  if h : j.val + 1 < p.deg + 1 then .loopHead r ⟨j.val + 1, h⟩
  else if h' : r.val + 1 < p.reps then .loopHead ⟨r.val + 1, h'⟩ (Fin.last _)
  else .initA

/-- After the marks of a loop have been cleared, the only outcome is to go to `clearTarget`
without adding a cell. -/
theorem clearNext_eq (r : Fin p.reps) (j : Fin (p.deg + 1)) :
    clearNext r j = [.goto (clearTarget r j) none none] := by
  unfold clearNext clearTarget
  split_ifs <;> rfl

/-- After the marks of a loop that is not the outermost have been cleared, the program is at
the head of the loop above it. -/
theorem clearTarget_of_lt (r : Fin p.reps) (j : ℕ) (hj : j + 1 < p.deg + 1) :
    clearTarget r ⟨j, by omega⟩ = Node.loopHead r ⟨j + 1, hj⟩ := by
  simp [clearTarget, hj]

/-- After the marks of the outermost loop have been cleared in a repetition that is not the
last, the program is at the head of the outermost loop in the next repetition. -/
theorem clearTarget_last_of_lt (r : Fin p.reps) (h : r.val + 1 < p.reps) :
    clearTarget r (Fin.last p.deg) = Node.loopHead ⟨r.val + 1, h⟩ (Fin.last p.deg) := by
  simp [clearTarget, h]

/-- After the marks of the outermost loop have been cleared in the last repetition, the program
is at the initialisation. -/
theorem clearTarget_last_of_not (r : Fin p.reps) (h : ¬ r.val + 1 < p.reps) :
    clearTarget r (Fin.last p.deg) = Node.initA := by
  simp [clearTarget, h]

/-- The runs of the transducer of the head of a loop: it marks the first eligible cell and
tells whether there was one. -/
theorem loopHead_runs (r : Fin p.reps) (j : Fin (p.deg + 1)) (x : List (Cell p)) (s : Bool)
    (y : List (Cell p)) :
    (prog p).Runs (Node.loopHead r j) x s y ↔ s = x.any (eligible j) ∧ y = markFirst j x := by
  change (Transducer.mealy false (headStep j)).Runs x s y ↔ _
  rw [Transducer.mealy_runs_iff, mealyRun_headStep_false, Prod.mk.injEq]

/-- On a region without eligible cells the head of a loop changes nothing and goes to the node
that clears the marks of the loop. -/
theorem loopHead_detStep_none (r : Fin p.reps) (j : Fin (p.deg + 1)) (x : List (Cell p))
    (h : x.countP (eligible j) = 0) :
    (prog p).DetStep (Node.loopHead r j) x (Node.loopClear r j) x := by
  have ha : x.any (eligible j) = false := by
    rw [any_eligible_eq, h]
    rfl
  refine ⟨false, x, none, none, ?_, ?_, rfl, by simp⟩
  · exact (loopHead_runs r j x false x).mpr ⟨ha.symm, (markFirst_eq_self j x h).symm⟩
  · intro s' y' hr
    obtain ⟨rfl, rfl⟩ := (loopHead_runs r j x s' y').mp hr
    exact ⟨ha, markFirst_eq_self j x h⟩

/-- On a region with an eligible cell the head of the doubling loop marks the first eligible
cell, adds a marked cell at the right end, and repeats. -/
theorem loopHead_detStep_double (r : Fin p.reps) (j : Fin (p.deg + 1)) (hj : j.val = 0)
    (x : List (Cell p)) (h : 0 < x.countP (eligible j)) :
    (prog p).DetStep (Node.loopHead r j) x (Node.loopHead r j)
      (markFirst j x ++ [Cell.padMarked p]) := by
  have ha : x.any (eligible j) = true := by
    rw [any_eligible_eq]
    exact decide_eq_true h
  refine ⟨true, markFirst j x, some (Cell.padMarked p), none, ?_, ?_, ?_, by simp [grow]⟩
  · exact (loopHead_runs r j x true _).mpr ⟨ha.symm, rfl⟩
  · intro s' y' hr
    obtain ⟨rfl, rfl⟩ := (loopHead_runs r j x s' y').mp hr
    exact ⟨ha, rfl⟩
  · change headNext r j true = _
    simp [headNext, hj]

/-- On a region with an eligible cell the head of a loop above the doubling loop marks the
first eligible cell and enters the loop below. -/
theorem loopHead_detStep_enter (r : Fin p.reps) (j : ℕ) (hj : j + 1 < p.deg + 1)
    (x : List (Cell p)) (h : 0 < x.countP (eligible ⟨j + 1, hj⟩)) :
    (prog p).DetStep (Node.loopHead r ⟨j + 1, hj⟩) x (Node.loopHead r ⟨j, by omega⟩)
      (markFirst ⟨j + 1, hj⟩ x) := by
  have ha : x.any (eligible ⟨j + 1, hj⟩) = true := by
    rw [any_eligible_eq]
    exact decide_eq_true h
  refine ⟨true, markFirst ⟨j + 1, hj⟩ x, none, none, ?_, ?_, ?_, by simp⟩
  · exact (loopHead_runs r _ x true _).mpr ⟨ha.symm, rfl⟩
  · intro s' y' hr
    obtain ⟨rfl, rfl⟩ := (loopHead_runs r _ x s' y').mp hr
    exact ⟨ha, rfl⟩
  · change headNext r ⟨j + 1, hj⟩ true = _
    simp [headNext]

/-- The node that ends the loop `j` clears the marks of the loop and goes to `clearTarget`. -/
theorem loopClear_detStep (r : Fin p.reps) (j : Fin (p.deg + 1)) (x : List (Cell p)) :
    (prog p).DetStep (Node.loopClear r j) x (clearTarget r j) (x.map (setMark · j false)) := by
  refine ⟨(), x.map (setMark · j false), none, none, ?_, ?_, clearNext_eq r j, by simp⟩
  · exact (Transducer.mealy_runs_iff () _ _ x _).mpr (by rw [Transducer.mealyRun_map])
  · intro s' y' hr
    have h' := (Transducer.mealy_runs_iff () _ s' x y').mp hr
    rw [Transducer.mealyRun_map] at h'
    exact ⟨rfl, congrArg Prod.snd h'⟩

end Lax238815Proofs.Alternation.SpaceInTime
