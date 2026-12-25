import Lax238815Proofs.Alternation.SpaceInTime.Program

/-!
# The first sweep

The start node reads the region once. If the region has at most one cell, or contains a cell
that is not one of the two bit cells, the machine halts at the end of this sweep. Otherwise the
region consists of the bit cells of an input `w` of length at least two; the sweep adds the two
endmarker cells and hands over to the layout routine.
-/

namespace Lax238815Proofs.Alternation.SpaceInTime

open Lax434930.SpaceMachines Lax434930.PolynomialTime

variable {p : Params}

/-- The first sweep leaves the region unchanged. -/
theorem mealyRun_startStep_snd (s : StartState) (x : List (Cell p)) :
    (Transducer.mealyRun startStep s x).2 = x := by
  induction x generalizing s with
  | nil => rfl
  | cons c x ih =>
    have : (startStep s c).2 = c := by
      cases s <;> simp only [startStep] <;> split_ifs <;> rfl
    simp [Transducer.mealyRun, ih, this]

/-- Once the first sweep has read a cell that is not a bit cell, it remembers this. -/
theorem mealyRun_startStep_bad (x : List (Cell p)) :
    (Transducer.mealyRun startStep StartState.bad x).1 = StartState.bad := by
  induction x with
  | nil => rfl
  | cons c x ih => simpa [Transducer.mealyRun, startStep] using ih

/-- A cell that is not a bit cell sends the first sweep to its rejecting state. -/
theorem startStep_not_bit (s : StartState) (c : Cell p) (hc : ∀ v, c ≠ Cell.bit p v) :
    (startStep s c).1 = StartState.bad := by
  cases s <;> simp [startStep, hc]

/-- After at least two bit cells, further bit cells do not change the state of the first
sweep. -/
theorem mealyRun_startStep_many (w : Word) :
    (Transducer.mealyRun startStep StartState.many (w.map (Cell.bit p))).1 = StartState.many := by
  induction w with
  | nil => rfl
  | cons v w ih =>
    have : (startStep StartState.many (Cell.bit p v)).1 = StartState.many := by
      cases v <;> simp [startStep]
    simpa [Transducer.mealyRun, this] using ih

/-- The state in which the first sweep ends on the bit cells of the word `w`. -/
def startState : Word → StartState
  | [] => .empty
  | [v] => .one v
  | _ :: _ :: _ => .many

/-- The first sweep on the bit cells of a word ends in the state that tells whether the word
has no, one or more letters. -/
theorem mealyRun_startStep_bits (w : Word) :
    (Transducer.mealyRun startStep StartState.empty (w.map (Cell.bit p))).1 = startState w := by
  have hne : Cell.bit p true ≠ Cell.bit p false := fun h => by
    simpa using Cell.bit_injective p h
  match w with
  | [] => rfl
  | [v] => cases v <;> simp [Transducer.mealyRun, startStep, startState, hne]
  | v :: u :: w =>
    have h1 : (startStep StartState.empty (Cell.bit p v)).1 = StartState.one v := by
      cases v <;> simp [startStep, hne]
    have h2 : (startStep (StartState.one v) (Cell.bit p u)).1 = StartState.many := by
      cases u <;> simp [startStep]
    simp only [List.map_cons, Transducer.mealyRun, h1, h2, startState]
    exact mealyRun_startStep_many w

/-- If the first sweep does not end in its rejecting state, the region consists of bit
cells. -/
theorem exists_bits_of_ne_bad (s : StartState) (x : List (Cell p))
    (h : (Transducer.mealyRun startStep s x).1 ≠ StartState.bad) :
    ∃ w : Word, x = w.map (Cell.bit p) := by
  induction x generalizing s with
  | nil => exact ⟨[], rfl⟩
  | cons c x ih =>
    by_cases hc : ∃ v, c = Cell.bit p v
    · obtain ⟨v, rfl⟩ := hc
      obtain ⟨w, rfl⟩ := ih _ h
      exact ⟨v :: w, rfl⟩
    · have hc' : ∀ v, c ≠ Cell.bit p v := fun v hv => hc ⟨v, hv⟩
      simp only [Transducer.mealyRun, startStep_not_bit s c hc', mealyRun_startStep_bad] at h
      exact (h rfl).elim

/-- The runs of the transducer of the start node. -/
theorem start_runs (x : List (Cell p)) (s : StartState) (y : List (Cell p)) :
    (prog p).Runs Node.start x s y ↔
      s = (Transducer.mealyRun startStep StartState.empty x).1 ∧ y = x := by
  change (Transducer.mealy StartState.empty startStep).Runs x s y ↔ _
  rw [Transducer.mealy_runs_iff, Prod.ext_iff, mealyRun_startStep_snd]

/-- The outcomes of the start node. -/
theorem next_start (s : ((prog p).trans Node.start).S) :
    (prog p).next Node.start s = startNext s := rfl

/-- A verdict is not an outcome that continues. -/
theorem goto_ne_verdict (v : Bool) (k : Node p) (gr gl : Option (Cell p)) :
    Outcome.goto k gr gl ≠ verdict v := by
  cases v <;> simp [verdict]

/-- On an input of length at most one the machine accepts exactly when the table says so. -/
theorem start_acc_short (w : Word) (hw : w.length < 2) :
    (prog p).Acc Node.start (w.map (Cell.bit p)) ↔ p.short w = true := by
  rw [SweepProgram.acc_iff_exists rfl]
  have hnext : startNext (p := p) (startState w) = [verdict (p.short w)] := by
    match w, hw with
    | [], _ => rfl
    | [v], _ => rfl
    | _ :: _ :: _, hw => simp at hw
  constructor
  · rintro ⟨s, y, hr, o, ho, hg⟩
    obtain ⟨rfl, rfl⟩ := (start_runs _ s y).mp hr
    rw [next_start, mealyRun_startStep_bits, hnext] at ho
    obtain rfl := List.mem_singleton.mp ho
    by_contra hne
    simp [verdict, hne, SweepProgram.Good] at hg
  · intro h
    refine ⟨_, _, (start_runs _ _ _).mpr ⟨rfl, rfl⟩, .accept, ?_, trivial⟩
    rw [next_start, mealyRun_startStep_bits, hnext, h]
    exact List.mem_singleton_self _

/-- On a region with at most one cell, or with a cell that is not a bit cell, the machine halts
at the end of the first sweep. -/
theorem start_within_short (x : List (Cell p))
    (hx : x.length < 2 ∨ ∀ w : Word, x ≠ w.map (Cell.bit p)) :
    (prog p).Within (x.length + 1) Node.start x := by
  refine SweepProgram.within_iff.mpr ⟨le_rfl, fun s y k' gr gl hr ho => ?_⟩
  exfalso
  obtain ⟨rfl, -⟩ := (start_runs _ s y).mp hr
  rw [next_start] at ho
  by_cases hb : (Transducer.mealyRun startStep StartState.empty x).1 = StartState.bad
  · rw [hb] at ho
    simp [startNext] at ho
  · obtain ⟨w, rfl⟩ := exists_bits_of_ne_bad _ x hb
    rcases hx with hx | hx
    · rw [mealyRun_startStep_bits] at ho
      match w, hx with
      | [], _ => exact goto_ne_verdict _ _ _ _ (List.mem_singleton.mp ho)
      | [v], _ => exact goto_ne_verdict _ _ _ _ (List.mem_singleton.mp ho)
      | _ :: _ :: _, hx => simp at hx
    · exact hx w rfl

/-- On an input of length at least two the first sweep adds the two endmarker cells and goes
to the node after the start. -/
theorem start_detStep (w : Word) (hw : 2 ≤ w.length) :
    (prog p).DetStep Node.start (w.map (Cell.bit p)) (afterStart p) (frame p w) := by
  have hs : startState w = StartState.many := by
    match w, hw with
    | [], hw => simp at hw
    | [v], hw => simp at hw
    | _ :: _ :: _, _ => rfl
  refine ⟨StartState.many, w.map (Cell.bit p), some (Cell.rightEnd p), some (Cell.leftEnd p),
    ?_, ?_, rfl, by simp [grow, frame]⟩
  · exact (start_runs _ _ _).mpr ⟨by rw [mealyRun_startStep_bits, hs], rfl⟩
  · intro s' y' hr
    obtain ⟨rfl, rfl⟩ := (start_runs _ s' y').mp hr
    exact ⟨by rw [mealyRun_startStep_bits, hs], rfl⟩

end Lax238815Proofs.Alternation.SpaceInTime
