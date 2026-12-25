import Lax238815Proofs.Alternation.SpaceInTime.Program
import Lax238815Proofs.Alternation.SpaceInTime.Encoding

/-!
# Initialisation and the guess of the target

The statements of this file describe the three nodes that follow the layout, on an arbitrary
region.

* The initialisation sweep writes the track `initTrack` on the track `a` and fills the counter.
* The node `guessB` existentially replaces the track `b` by an arbitrary track.
* The node `checkB` continues exactly when the terminal check accepts the track `b`.
-/

namespace Lax238815Proofs.Alternation.SpaceInTime

open Lax434930.SpaceMachines Lax434930.PolynomialTime

variable {p : Params}

/-! ### Tracks of modified regions -/

/-- Writing a track of the right length on the track `b` keeps the length of the region. -/
@[simp] theorem length_setB (x : List (Cell p)) (B : List (Sym p.N)) (h : B.length = x.length) :
    (setB x B).length = x.length := by
  simp [setB, h]

/-- Writing on the track `b` keeps the input track. -/
@[simp] theorem inpT_setB (x : List (Cell p)) (B : List (Sym p.N)) (h : B.length = x.length) :
    inpT (setB x B) = inpT x := by
  induction x generalizing B with
  | nil => simp [setB, inpT]
  | cons c x ih =>
    cases B with
    | nil => simp at h
    | cons s B =>
      have := ih B (by simpa using h)
      simp_all [setB, inpT]

/-- Writing on the track `b` keeps the track `a`. -/
@[simp] theorem aT_setB (x : List (Cell p)) (B : List (Sym p.N)) (h : B.length = x.length) :
    aT (setB x B) = aT x := by
  induction x generalizing B with
  | nil => simp [setB, aT]
  | cons c x ih =>
    cases B with
    | nil => simp at h
    | cons s B =>
      have := ih B (by simpa using h)
      simp_all [setB, aT]

/-- After a track of the right length is written on the track `b`, it is the track `b`. -/
@[simp] theorem bT_setB (x : List (Cell p)) (B : List (Sym p.N)) (h : B.length = x.length) :
    bT (setB x B) = B := by
  induction x generalizing B with
  | nil =>
    cases B with
    | nil => rfl
    | cons s B => simp at h
  | cons c x ih =>
    cases B with
    | nil => simp at h
    | cons s B =>
      have := ih B (by simpa using h)
      simp_all [setB, bT]

/-- Writing on the track `b` keeps the value of the counter. -/
@[simp] theorem ctrSum_setB (x : List (Cell p)) (B : List (Sym p.N)) (h : B.length = x.length) :
    ctrSum (setB x B) = ctrSum x := by
  induction x generalizing B with
  | nil => simp [setB, ctrSum]
  | cons c x ih =>
    cases B with
    | nil => simp at h
    | cons s B =>
      have := ih B (by simpa using h)
      simp_all [setB, ctrSum]

/-! ### Initialisation -/

/-- The region after the initialisation sweep: the track `a` holds the initial configuration
and every digit of the counter is the largest digit. -/
def initRegion (x : List (Cell p)) : List (Cell p) :=
  (Transducer.mealyRun initStep true x).2

/-- The initialisation sweep keeps the length of the region. -/
@[simp] theorem length_initRegion (x : List (Cell p)) : (initRegion x).length = x.length := by
  simp [initRegion]

/-- The initialisation node makes one deterministic round trip. -/
theorem initA_detStep (x : List (Cell p)) :
    (prog p).DetStep Node.initA x Node.guessB (initRegion x) := by
  refine ⟨(Transducer.mealyRun initStep true x).1, (Transducer.mealyRun initStep true x).2,
    none, none, ?_, ?_, rfl, by simp [initRegion]⟩
  · exact (Transducer.mealy_runs_iff true initStep _ x _).mpr rfl
  · intro s' y' h
    have h' := (Transducer.mealy_runs_iff true initStep s' x y').mp h
    exact ⟨congrArg Prod.fst h', congrArg Prod.snd h'⟩

/-- The initialisation leaves the input track unchanged. -/
theorem inpT_initRegion (x : List (Cell p)) : inpT (initRegion x) = inpT x := by
  have key : ∀ (f : Bool) (x : List (Cell p)),
      inpT (Transducer.mealyRun initStep f x).2 = inpT x := by
    intro f x
    induction x generalizing f with
    | nil => rfl
    | cons c x ih => simpa [Transducer.mealyRun, inpT, initStep] using ih false
  exact key true x

/-- The initialisation writes the initial track on the track `a`. -/
theorem aT_initRegion (x : List (Cell p)) : aT (initRegion x) = initTrack p.N x.length := by
  have key : ∀ x : List (Cell p), aT (Transducer.mealyRun initStep false x).2 =
      List.replicate x.length (initSym p.N false) := by
    intro x
    induction x with
    | nil => rfl
    | cons c x ih =>
      simp only [aT] at ih
      simp [Transducer.mealyRun, aT, initStep, ih, List.replicate_succ]
  cases x with
  | nil => rfl
  | cons c x =>
    have := key x
    simp only [aT] at this
    simp [initRegion, Transducer.mealyRun, aT, initStep, this, initTrack, List.range_succ_eq_map,
      List.map_map, Function.comp_def]

/-- The initialisation sets the counter to `p.digit` times the number of cells. -/
theorem ctrSum_initRegion (x : List (Cell p)) : ctrSum (initRegion x) = p.digit * x.length := by
  have key : ∀ (f : Bool) (x : List (Cell p)),
      ctrSum (Transducer.mealyRun initStep f x).2 = p.digit * x.length := by
    intro f x
    induction x generalizing f with
    | nil => rfl
    | cons c x ih =>
      have := ih false
      simp only [ctrSum] at this
      simp [Transducer.mealyRun, ctrSum, initStep, this]
      ring
  exact key true x

/-! ### Guessing and checking the target -/

/-- From the node `guessB` the program accepts exactly when it accepts from the node `checkB`
for some content of the track `b`. -/
theorem guessB_acc_iff (x : List (Cell p)) :
    (prog p).Acc Node.guessB x ↔
      ∃ B : List (Sym p.N), B.length = x.length ∧ (prog p).Acc Node.checkB (setB x B) := by
  rw [SweepProgram.acc_iff_exists rfl]
  constructor
  · rintro ⟨s, y, hr, o, ho, hg⟩
    obtain ⟨B, hB, -, rfl⟩ := (Transducer.guess_run_iff p.syms _ x y).mp hr
    obtain rfl : o = .goto Node.checkB none none := List.mem_singleton.mp ho
    exact ⟨B, hB, by simpa [SweepProgram.Good, setB] using hg⟩
  · rintro ⟨B, hB, h⟩
    refine ⟨(), setB x B, ?_, .goto Node.checkB none none, List.mem_singleton_self _, ?_⟩
    · exact (Transducer.guess_run_iff p.syms _ x _).mpr ⟨B, hB, fun a _ => p.mem_syms a, rfl⟩
    · simpa [SweepProgram.Good, setB] using h

/-- The time bound across the node `guessB`. -/
theorem guessB_within (x : List (Cell p)) (t : ℕ)
    (h : ∀ B : List (Sym p.N), B.length = x.length → (prog p).Within t Node.checkB (setB x B)) :
    (prog p).Within (2 * x.length + 5 + t) Node.guessB x := by
  refine SweepProgram.within_of_forall fun s y k' gr gl hr ho => ?_
  obtain ⟨B, hB, -, rfl⟩ := (Transducer.guess_run_iff p.syms _ x y).mp hr
  obtain ⟨rfl, rfl, rfl⟩ : k' = Node.checkB ∧ gr = none ∧ gl = none := by
    simpa using List.mem_singleton.mp ho
  simpa [setB] using h B hB

/-- The terminal check as a Mealy machine on cells: the cells are unchanged and the final
state is the state of the check on the input track and the track `b`. -/
theorem mealyRun_term (s : TermState p.N) (x : List (Cell p)) :
    Transducer.mealyRun (fun s (c : Cell p) => (termStep s c.inp c.b, c)) s x =
      ((List.zip (inpT x) (bT x)).foldl (fun s t => termStep s t.1 t.2) s, x) := by
  induction x generalizing s with
  | nil => rfl
  | cons c x ih => simp [Transducer.mealyRun, ih, inpT, bT]

/-- The only run of the node `checkB`. -/
theorem checkB_runs (x : List (Cell p)) (s : TermState p.N) (y : List (Cell p)) :
    (prog p).Runs Node.checkB x s y ↔ s = termRun (inpT x) (bT x) ∧ x = y := by
  change (Transducer.mealy termInit
    fun s (c : Cell p) => (termStep s c.inp c.b, c)).Runs x s y ↔ _
  rw [Transducer.mealy_runs_iff, mealyRun_term]
  simp [termRun, eq_comm]

/-- The outcomes of the node `checkB`. -/
theorem next_checkB (s : TermState p.N) :
    (prog p).next Node.checkB s =
      if termAccept s then [Outcome.goto Node.dec none none] else [Outcome.reject] := rfl

/-- From the node `checkB` the program accepts exactly when the terminal check accepts the
track `b` and the program accepts from the node `dec`. -/
theorem checkB_acc_iff (x : List (Cell p)) :
    (prog p).Acc Node.checkB x ↔ termOK (inpT x) (bT x) ∧ (prog p).Acc Node.dec x := by
  rw [SweepProgram.acc_iff_exists rfl]
  have hlen : (bT x).length = (inpT x).length := by simp [bT, inpT]
  constructor
  · rintro ⟨s, y, hr, o, ho, hg⟩
    obtain ⟨rfl, rfl⟩ := (checkB_runs x s y).mp hr
    rw [next_checkB] at ho
    by_cases ht : termAccept (termRun (inpT x) (bT x)) = true
    · rw [if_pos ht] at ho
      obtain rfl := List.mem_singleton.mp ho
      exact ⟨⟨hlen, ht⟩, by simpa [SweepProgram.Good] using hg⟩
    · rw [if_neg ht] at ho
      obtain rfl := List.mem_singleton.mp ho
      exact hg.elim
  · rintro ⟨⟨-, ht⟩, h⟩
    refine ⟨_, x, (checkB_runs x _ x).mpr ⟨rfl, rfl⟩, .goto Node.dec none none, ?_, ?_⟩
    · rw [next_checkB, if_pos ht]
      exact List.mem_singleton_self _
    · simpa [SweepProgram.Good] using h

/-- The time bound across the node `checkB`. -/
theorem checkB_within (x : List (Cell p)) (t : ℕ) (h : (prog p).Within t Node.dec x) :
    (prog p).Within (2 * x.length + 5 + t) Node.checkB x := by
  refine SweepProgram.within_of_forall fun s y k' gr gl hr ho => ?_
  obtain ⟨rfl, rfl⟩ := (checkB_runs x s y).mp hr
  rw [next_checkB] at ho
  by_cases ht : termAccept (termRun (inpT x) (bT x)) = true
  · rw [if_pos ht] at ho
    obtain ⟨rfl, rfl, rfl⟩ : k' = Node.dec ∧ gr = none ∧ gl = none := by
      simpa using List.mem_singleton.mp ho
    simpa using h
  · rw [if_neg ht] at ho
    simp at ho

end Lax238815Proofs.Alternation.SpaceInTime
