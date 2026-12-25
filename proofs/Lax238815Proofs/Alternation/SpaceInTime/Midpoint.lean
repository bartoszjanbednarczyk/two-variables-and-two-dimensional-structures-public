import Lax238815Proofs.Alternation.SpaceInTime.Program
import Lax434930Proofs.SavitchProofs.Reachability

/-!
# The midpoint recursion

From the node `dec`, with the value `v` of the counter, the program accepts exactly when the
track `b` is reachable from the track `a` by a walk of length at most `2 ^ v` in the step
relation of the step check. For `v = 0` the final sweep checks that the tracks are equal or in
the step relation. For `v + 1` one sweep decrements the counter, an existential sweep guesses
the middle of the walk on the track `g`, and a universal choice continues with the pair `a`,
`g` or with the pair `g`, `b`; a walk of length at most `2 ^ (v + 1)` splits into two walks of
length at most `2 ^ v`.
-/

namespace Lax238815Proofs.Alternation.SpaceInTime

open Lax434930.SpaceMachines Lax434930.PolynomialTime
open Lax434930Proofs.SavitchDefinitions

variable {p : Params}

/-! ### The decrementing sweep -/

/-- Once a digit has been lowered, the decrementing sweep changes nothing. -/
theorem mealyRun_decStep_true (x : List (Cell p)) :
    Transducer.mealyRun decStep true x = (true, x) := by
  induction x with
  | nil => rfl
  | cons c x ih => simp [Transducer.mealyRun, decStep, ih]

/-- The decrementing sweep on a region whose counter is zero changes nothing and reports that
no digit was lowered. -/
theorem mealyRun_decStep_zero (x : List (Cell p)) (h : ctrSum x = 0) :
    Transducer.mealyRun decStep false x = (false, x) := by
  induction x with
  | nil => rfl
  | cons c x ih =>
    have hc : c.ctr.val = 0 ∧ ctrSum x = 0 := by simpa [ctrSum] using h
    simp [Transducer.mealyRun, decStep, hc.1, ih hc.2]

/-- The decrementing sweep on a region whose counter is positive lowers the counter by one,
reports it, and leaves the other tracks unchanged. -/
theorem mealyRun_decStep_pos (x : List (Cell p)) (h : ctrSum x ≠ 0) :
    (Transducer.mealyRun decStep false x).1 = true ∧
      ctrSum (Transducer.mealyRun decStep false x).2 + 1 = ctrSum x ∧
      inpT (Transducer.mealyRun decStep false x).2 = inpT x ∧
      aT (Transducer.mealyRun decStep false x).2 = aT x ∧
      bT (Transducer.mealyRun decStep false x).2 = bT x := by
  induction x with
  | nil => simp [ctrSum] at h
  | cons c x ih =>
    by_cases hc : c.ctr.val = 0
    · have hx : ctrSum x ≠ 0 := by simpa [ctrSum, hc] using h
      obtain ⟨h1, h2, h3, h4, h5⟩ := ih hx
      simp only [ctrSum, inpT, aT, bT] at h2 h3 h4 h5 ⊢
      simp [Transducer.mealyRun, decStep, hc, h1, h3, h4, h5]
      omega
    · simp only [ctrSum, inpT, aT, bT]
      simp [Transducer.mealyRun, decStep, hc, mealyRun_decStep_true]
      omega

/-! ### The nodes of the loop -/

/-- The transducer of the node `dec` has exactly one run, that of the decrementing sweep. -/
theorem dec_runs (x : List (Cell p)) (s : Bool) (y : List (Cell p)) :
    (prog p).Runs Node.dec x s y ↔ (s, y) = Transducer.mealyRun decStep false x :=
  Transducer.mealy_runs_iff false decStep s x y

/-- With the counter at zero, the node `dec` goes to the final check without changing the
region. -/
theorem dec_detStep_zero (x : List (Cell p)) (h : ctrSum x = 0) :
    (prog p).DetStep Node.dec x Node.final x := by
  refine ⟨false, x, none, none, ?_, ?_, rfl, by simp⟩
  · exact (dec_runs x false x).mpr (mealyRun_decStep_zero x h).symm
  · intro s' y' hr
    have h' := (dec_runs x s' y').mp hr
    rw [mealyRun_decStep_zero x h] at h'
    exact ⟨congrArg Prod.fst h', congrArg Prod.snd h'⟩

/-- The region after the decrementing sweep. -/
def decRegion (x : List (Cell p)) : List (Cell p) :=
  (Transducer.mealyRun decStep false x).2

/-- With a positive counter, the node `dec` lowers the counter and goes to the guess of the
middle. -/
theorem dec_detStep_pos (x : List (Cell p)) (h : ctrSum x ≠ 0) :
    (prog p).DetStep Node.dec x Node.guessG (decRegion x) := by
  have h1 := (mealyRun_decStep_pos x h).1
  refine ⟨true, decRegion x, none, none, ?_, ?_, rfl, by simp⟩
  · exact (dec_runs x true _).mpr (Prod.ext h1.symm rfl)
  · intro s' y' hr
    have h' := (dec_runs x s' y').mp hr
    exact ⟨(congrArg Prod.fst h').trans h1, congrArg Prod.snd h'⟩

/-- The decrementing sweep keeps the length of the region. -/
@[simp] theorem length_decRegion (x : List (Cell p)) : (decRegion x).length = x.length := by
  simp [decRegion]

/-- The node `guessG` accepts exactly when, for some track of the length of the region written on
the track `g`, the node `branch` accepts. -/
theorem guessG_acc_iff (x : List (Cell p)) :
    (prog p).Acc Node.guessG x ↔
      ∃ G : List (Sym p.N), G.length = x.length ∧ (prog p).Acc Node.branch (setG x G) := by
  rw [SweepProgram.acc_iff_exists rfl]
  constructor
  · rintro ⟨s, y, hr, o, ho, hg⟩
    obtain ⟨G, hG, -, rfl⟩ := (Transducer.guess_run_iff p.syms _ x y).mp hr
    obtain rfl : o = .goto Node.branch none none := List.mem_singleton.mp ho
    exact ⟨G, hG, by simpa [SweepProgram.Good, setG] using hg⟩
  · rintro ⟨G, hG, h⟩
    refine ⟨(), setG x G, ?_, .goto Node.branch none none, List.mem_singleton_self _, ?_⟩
    · exact (Transducer.guess_run_iff p.syms _ x _).mpr ⟨G, hG, fun a _ => p.mem_syms a, rfl⟩
    · simpa [SweepProgram.Good, setG] using h

/-- The time of the node `guessG`: one round trip, and then the time of the node `branch` for the
guessed track. -/
theorem guessG_within (x : List (Cell p)) (t : ℕ)
    (h : ∀ G : List (Sym p.N), G.length = x.length → (prog p).Within t Node.branch (setG x G)) :
    (prog p).Within (2 * x.length + 5 + t) Node.guessG x := by
  refine SweepProgram.within_of_forall fun s y k' gr gl hr ho => ?_
  obtain ⟨G, hG, -, rfl⟩ := (Transducer.guess_run_iff p.syms _ x y).mp hr
  obtain ⟨rfl, rfl, rfl⟩ : k' = Node.branch ∧ gr = none ∧ gl = none := by
    simpa using List.mem_singleton.mp ho
  simpa [setG] using h G hG

/-- The transducer of the node `branch` has exactly one run, which changes nothing. -/
theorem branch_runs (x : List (Cell p)) (s : Unit) (y : List (Cell p)) :
    (prog p).Runs Node.branch x s y ↔ x = y := by
  change (Transducer.mealy () fun (_ : Unit) (c : Cell p) => ((), c)).Runs x s y ↔ _
  rw [Transducer.mealy_runs_iff, Transducer.mealyRun_map]
  simp [eq_comm]

/-- The two outcomes of the node `branch`. -/
theorem next_branch (s : ((prog p).trans Node.branch).S) :
    (prog p).next Node.branch s =
      [Outcome.goto Node.copyB none none, Outcome.goto Node.copyA none none] := rfl

/-- The universal node accepts exactly when both continuations accept. -/
theorem branch_acc_iff (x : List (Cell p)) :
    (prog p).Acc Node.branch x ↔ (prog p).Acc Node.copyB x ∧ (prog p).Acc Node.copyA x := by
  rw [SweepProgram.acc_iff_forall rfl]
  constructor
  · intro h
    have hB := h () x ((branch_runs x () x).mpr rfl) (.goto Node.copyB none none)
      (by rw [next_branch]; simp)
    have hA := h () x ((branch_runs x () x).mpr rfl) (.goto Node.copyA none none)
      (by rw [next_branch]; simp)
    exact ⟨by simpa [SweepProgram.Good] using hB, by simpa [SweepProgram.Good] using hA⟩
  · rintro ⟨hB, hA⟩ s y hr o ho
    obtain rfl := (branch_runs x s y).mp hr
    rw [next_branch] at ho
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl
    · simpa [SweepProgram.Good] using hB
    · simpa [SweepProgram.Good] using hA

/-- The time of the node `branch`: one round trip, and then the time of the two nodes that copy
the guessed track. -/
theorem branch_within (x : List (Cell p)) (t : ℕ) (hB : (prog p).Within t Node.copyB x)
    (hA : (prog p).Within t Node.copyA x) :
    (prog p).Within (2 * x.length + 5 + t) Node.branch x := by
  refine SweepProgram.within_of_forall fun s y k' gr gl hr ho => ?_
  obtain rfl := (branch_runs x s y).mp hr
  rw [next_branch] at ho
  simp only [List.mem_cons, List.not_mem_nil, or_false, Outcome.goto.injEq] at ho
  rcases ho with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · simpa using hB
  · simpa using hA

/-- The node `copyB` copies the track `g` to the track `b`. -/
theorem copyB_detStep (x : List (Cell p)) :
    (prog p).DetStep Node.copyB x Node.dec (x.map fun c => { c with b := c.g }) := by
  refine ⟨(), x.map fun c => { c with b := c.g }, none, none, ?_, ?_, rfl, by simp⟩
  · change (Transducer.mealy () fun (_ : Unit) (c : Cell p) =>
      ((), { c with b := c.g })).Runs x () _
    rw [Transducer.mealy_runs_iff, Transducer.mealyRun_map]
  · intro s' y' hr
    change (Transducer.mealy () fun (_ : Unit) (c : Cell p) =>
      ((), { c with b := c.g })).Runs x s' y' at hr
    rw [Transducer.mealy_runs_iff, Transducer.mealyRun_map] at hr
    exact ⟨rfl, congrArg Prod.snd hr⟩

/-- The node `copyA` copies the track `g` to the track `a`. -/
theorem copyA_detStep (x : List (Cell p)) :
    (prog p).DetStep Node.copyA x Node.dec (x.map fun c => { c with a := c.g }) := by
  refine ⟨(), x.map fun c => { c with a := c.g }, none, none, ?_, ?_, rfl, by simp⟩
  · change (Transducer.mealy () fun (_ : Unit) (c : Cell p) =>
      ((), { c with a := c.g })).Runs x () _
    rw [Transducer.mealy_runs_iff, Transducer.mealyRun_map]
  · intro s' y' hr
    change (Transducer.mealy () fun (_ : Unit) (c : Cell p) =>
      ((), { c with a := c.g })).Runs x s' y' at hr
    rw [Transducer.mealy_runs_iff, Transducer.mealyRun_map] at hr
    exact ⟨rfl, congrArg Prod.snd hr⟩

/-- The step check as a Mealy machine on cells. -/
theorem mealyRun_final (s : FinalState p.N) (x : List (Cell p)) :
    Transducer.mealyRun (fun s (c : Cell p) => (finalStep s c.inp c.a c.b, c)) s x =
      ((List.zip (inpT x) (List.zip (aT x) (bT x))).foldl
        (fun s t => finalStep s t.1 t.2.1 t.2.2) s, x) := by
  induction x generalizing s with
  | nil => rfl
  | cons c x ih => simp [Transducer.mealyRun, ih, inpT, aT, bT]

/-- The transducer of the node `final` has exactly one run; it changes nothing and ends in the
final state of the step check on the tracks of the region. -/
theorem final_runs (x : List (Cell p)) (s : FinalState p.N) (y : List (Cell p)) :
    (prog p).Runs Node.final x s y ↔ s = finalRun (inpT x) (aT x) (bT x) ∧ x = y := by
  change (Transducer.mealy finalInit
    fun s (c : Cell p) => (finalStep s c.inp c.a c.b, c)).Runs x s y ↔ _
  rw [Transducer.mealy_runs_iff, mealyRun_final]
  simp [finalRun, eq_comm]

/-- The outcome of the node `final`. -/
theorem next_final (s : ((prog p).trans Node.final).S) :
    (prog p).next Node.final s = [verdict (finalOK s)] := rfl

/-- The final node accepts exactly when the step check accepts. -/
theorem final_acc_iff (x : List (Cell p)) :
    (prog p).Acc Node.final x ↔ finalOK (finalRun (inpT x) (aT x) (bT x)) = true := by
  rw [SweepProgram.acc_iff_exists rfl]
  constructor
  · rintro ⟨s, y, hr, o, ho, hg⟩
    obtain ⟨rfl, rfl⟩ := (final_runs x s y).mp hr
    rw [next_final] at ho
    obtain rfl := List.mem_singleton.mp ho
    by_contra hne
    simp [verdict, hne, SweepProgram.Good] at hg
  · intro h
    refine ⟨_, x, (final_runs x _ x).mpr ⟨rfl, rfl⟩, .accept, ?_, trivial⟩
    rw [next_final, h]
    exact List.mem_singleton_self _

/-- The final node halts at the end of its sweep. -/
theorem final_within (x : List (Cell p)) : (prog p).Within (x.length + 1) Node.final x := by
  refine SweepProgram.within_iff.mpr ⟨le_rfl, fun s y k' gr gl hr ho => ?_⟩
  rw [next_final] at ho
  have := List.mem_singleton.mp ho
  cases hv : finalOK s <;> simp [verdict, hv] at this

/-! ### Tracks of the regions of the loop -/

/-- Writing a track of the right length on the track `g` keeps the length of the region. -/
@[simp] theorem length_setG (x : List (Cell p)) (G : List (Sym p.N)) (h : G.length = x.length) :
    (setG x G).length = x.length := by
  simp [setG, h]

/-- The tracks after the middle has been guessed and copied to the track `b`. -/
theorem tracks_copyB (x : List (Cell p)) (G : List (Sym p.N)) (h : G.length = x.length) :
    inpT ((setG x G).map fun c => { c with b := c.g }) = inpT x ∧
      aT ((setG x G).map fun c => { c with b := c.g }) = aT x ∧
      bT ((setG x G).map fun c => { c with b := c.g }) = G ∧
      ctrSum ((setG x G).map fun c => { c with b := c.g }) = ctrSum x := by
  induction x generalizing G with
  | nil =>
    cases G with
    | nil => simp [setG, inpT, aT, bT, ctrSum]
    | cons s G => simp at h
  | cons c x ih =>
    cases G with
    | nil => simp at h
    | cons s G =>
      have := ih G (by simpa using h)
      simp_all [setG, inpT, aT, bT, ctrSum]

/-- The tracks after the middle has been guessed and copied to the track `a`. -/
theorem tracks_copyA (x : List (Cell p)) (G : List (Sym p.N)) (h : G.length = x.length) :
    inpT ((setG x G).map fun c => { c with a := c.g }) = inpT x ∧
      aT ((setG x G).map fun c => { c with a := c.g }) = G ∧
      bT ((setG x G).map fun c => { c with a := c.g }) = bT x ∧
      ctrSum ((setG x G).map fun c => { c with a := c.g }) = ctrSum x := by
  induction x generalizing G with
  | nil =>
    cases G with
    | nil => simp [setG, inpT, aT, bT, ctrSum]
    | cons s G => simp at h
  | cons c x ih =>
    cases G with
    | nil => simp at h
    | cons s G =>
      have := ih G (by simpa using h)
      simp_all [setG, inpT, aT, bT, ctrSum]

/-- The vertices of a walk in the step relation that starts at a track of the right length
have the right length. -/
theorem length_of_within {I : List (Option InputSymbol)} {k : ℕ} {A B : List (Sym p.N)}
    (h : Reachability.Within (stepRel I) k A B) (hA : A.length = I.length) :
    B.length = I.length := by
  obtain ⟨j, -, hw⟩ := h
  induction hw with
  | nil => exact hA
  | tail _ e _ => exact e.2.1

/-! ### The midpoint recursion -/

open Lax434930Proofs.SavitchProofs in
/-- From the node `dec` the program accepts exactly when the track `b` is reachable from the
track `a` by a walk of length at most `2 ^ v` in the step relation over the input track, where
`v` is the value of the counter. -/
theorem dec_acc_iff (x : List (Cell p)) :
    (prog p).Acc Node.dec x ↔
      Reachability.Within (stepRel (inpT x)) (2 ^ ctrSum x) (aT x) (bT x) := by
  have hA : ∀ x : List (Cell p), (aT x).length = (inpT x).length := fun x => by simp [aT, inpT]
  have hB : ∀ x : List (Cell p), (bT x).length = (inpT x).length := fun x => by simp [bT, inpT]
  induction hv : ctrSum x generalizing x with
  | zero =>
    rw [(dec_detStep_zero x hv).acc_iff, final_acc_iff, pow_zero, within_one]
    simp only [finalOK, Bool.or_eq_true, finalRun_fst_iff _ _ _ (hA x) (hB x), stepRel, hA x,
      hB x, true_and]
  | succ v ih =>
    have hpos : ctrSum x ≠ 0 := by omega
    obtain ⟨-, hc, hi, ha, hb⟩ := mealyRun_decStep_pos x hpos
    have hcv : ctrSum (decRegion x) = v := by
      have : ctrSum (decRegion x) + 1 = ctrSum x := hc
      omega
    rw [(dec_detStep_pos x hpos).acc_iff, guessG_acc_iff, pow_succ, Nat.mul_two,
      path_splitting]
    have key : ∀ G : List (Sym p.N), G.length = (decRegion x).length →
        ((prog p).Acc Node.branch (setG (decRegion x) G) ↔
          Reachability.Within (stepRel (inpT x)) (2 ^ v) (aT x) G ∧
            Reachability.Within (stepRel (inpT x)) (2 ^ v) G (bT x)) := by
      intro G hG
      obtain ⟨b1, b2, b3, b4⟩ := tracks_copyB (decRegion x) G hG
      obtain ⟨a1, a2, a3, a4⟩ := tracks_copyA (decRegion x) G hG
      have hi' : inpT (decRegion x) = inpT x := hi
      have ha' : aT (decRegion x) = aT x := ha
      have hb' : bT (decRegion x) = bT x := hb
      have e1 := ih _ (b4.trans hcv)
      have e2 := ih _ (a4.trans hcv)
      rw [b1, b2, b3, hi', ha'] at e1
      rw [a1, a2, a3, hi', hb'] at e2
      rw [branch_acc_iff, (copyB_detStep _).acc_iff, (copyA_detStep _).acc_iff]
      exact and_congr e1 e2
    constructor
    · rintro ⟨G, hG, hacc⟩
      exact ⟨G, (key G hG).mp hacc⟩
    · rintro ⟨G, h1, h2⟩
      have hG : G.length = (decRegion x).length := by
        have := length_of_within h1 (hA x)
        simpa [inpT] using this
      exact ⟨G, hG, (key G hG).mpr ⟨h1, h2⟩⟩

/-- From the node `dec` with the value `v` of the counter, every path takes at most
`(4 v + 2) (2 |x| + 5)` steps: at most `4 v + 2` round trips of at most `2 |x| + 5` steps. -/
theorem dec_within (x : List (Cell p)) :
    (prog p).Within ((4 * ctrSum x + 2) * (2 * x.length + 5)) Node.dec x := by
  induction hv : ctrSum x generalizing x with
  | zero =>
    refine ((dec_detStep_zero x hv).within (final_within x)).mono ?_
    omega
  | succ v ih =>
    have hpos : ctrSum x ≠ 0 := by omega
    obtain ⟨-, hc, -⟩ := mealyRun_decStep_pos x hpos
    have hcv : ctrSum (decRegion x) = v := by
      have : ctrSum (decRegion x) + 1 = ctrSum x := hc
      omega
    have hW : ∀ G : List (Sym p.N), G.length = (decRegion x).length →
        (prog p).Within (2 * x.length + 5 + ((4 * v + 2) * (2 * x.length + 5)))
          Node.copyB (setG (decRegion x) G) ∧
        (prog p).Within (2 * x.length + 5 + ((4 * v + 2) * (2 * x.length + 5)))
          Node.copyA (setG (decRegion x) G) := by
      intro G hG
      obtain ⟨-, -, -, b4⟩ := tracks_copyB (decRegion x) G hG
      obtain ⟨-, -, -, a4⟩ := tracks_copyA (decRegion x) G hG
      have hB := (copyB_detStep (setG (decRegion x) G)).within (ih _ (b4.trans hcv))
      have hA := (copyA_detStep (setG (decRegion x) G)).within (ih _ (a4.trans hcv))
      simp only [List.length_map, length_setG _ _ hG, length_decRegion] at hB hA
      exact ⟨hB, hA⟩
    have h2 := guessG_within (decRegion x) _ fun G hG =>
      (branch_within _ _ (hW G hG).1 (hW G hG).2).mono
        (le_of_eq (by rw [length_setG _ _ hG]))
    have h1 := (dec_detStep_pos x hpos).within h2
    refine h1.mono (le_of_eq ?_)
    simp only [length_decRegion]
    ring

end Lax238815Proofs.Alternation.SpaceInTime
