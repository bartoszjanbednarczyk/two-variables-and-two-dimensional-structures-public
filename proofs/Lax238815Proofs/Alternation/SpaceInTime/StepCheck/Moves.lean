import Lax238815Proofs.Alternation.SpaceInTime.StepCheck.Positions
import Lax238815Proofs.Alternation.SpaceInTime.TermCheck

/-!
# From positions to steps of the machine

The description by positions of two tracks related by the step check is matched with the step
relation of `N`. Three facts are needed. First, the moves that the step check observes are the
moves of `Machine.execute`: the input head is kept between the two endmarkers, and the work head
is kept on the first cell when it would move to its left. Second, a step between two
configurations with `L` work cells is spelled out in terms of their components. Third, two
tracks with the description by positions are encodings of configurations.
-/

namespace Lax238815Proofs.Alternation.SpaceInTime

open Lax434930.SpaceMachines Lax434930.PolynomialTime
open Lax434930Proofs.SavitchDefinitions.BoundedConfigurations

variable {N : Machine}

-- same statements as `read_left` and `read_right` of lax-434930, `SavitchProofs.InputRoutines`
/-- The input tape shows the left endmarker exactly at the position `0`. -/
theorem readInput_eq_leftEnd_iff (w : Word) (P : ℕ) : readInput w P = .leftEnd ↔ P = 0 := by
  cases P with
  | zero => simp [readInput]
  | succ P =>
    simp only [readInput]
    split <;> simp

/-- The input tape shows the right endmarker exactly at the positions from `|w| + 1` on. -/
theorem readInput_eq_rightEnd_iff (w : Word) (P : ℕ) :
    readInput w P = .rightEnd ↔ w.length + 1 ≤ P := by
  cases P with
  | zero => simp [readInput]
  | succ P =>
    simp only [readInput]
    split
    · next b h =>
      have := (List.getElem?_eq_some_iff.mp h).1
      simp only [reduceCtorEq, add_le_add_iff_right, false_iff, not_le, gt_iff_lt]
      omega
    · next h =>
      simpa using h

/-- For an input head at a position `P ≤ |w| + 1`: the position `P'` differs from `P` by the
move `mv` with a move off an endmarker replaced by no move, exactly when `P'` is the position
that `Machine.execute` gives the input head, namely the moved position clipped to `|w| + 1`. -/
theorem moved_effI_iff (w : Word) (mv : Move) (P P' : ℕ) (hP : P < w.length + 2) :
    Moved (effI mv (readInput w P)) P P' ↔ P' = min (mv.apply P) (w.length + 1) := by
  have h1 := readInput_eq_leftEnd_iff w P
  have h2 := readInput_eq_rightEnd_iff w P
  cases mv <;> cases hi : readInput w P <;> simp only [effI, Moved, Move.apply] <;>
    simp only [hi, reduceCtorEq, false_iff, true_iff, Order.add_one_le_iff, not_lt] at h1 h2 <;>
    omega

/-- For a work head at a position `H`: the position `H'` differs from `H` by the move `mv` with
a move to the left of the first cell replaced by no move, exactly when `H'` is the position that
`Machine.execute` gives the work head. -/
theorem moved_effW_iff (mv : Move) (H H' : ℕ) :
    Moved (effW mv (decide (H = 0))) H H' ↔ H' = mv.apply H := by
  by_cases h : H = 0 <;> cases mv <;>
    simp only [h, effW, Moved, Move.apply, decide_true, decide_false, zero_tsub, zero_add]
  all_goals omega

/-- A step of `N` between two configurations with `L` work cells, in terms of their components:
some action for the control state, the scanned input symbol and the scanned work symbol of the
first configuration gives the control state of the second, its input head is the moved input
head clipped to `|w| + 1`, its work head is the moved work head, and its work cells are those of
the first configuration except that the scanned cell holds the written symbol. -/
theorem step_expand_iff {n L : ℕ} (w : Word) (α β : Config N n L) :
    N.Step w (expand α) (expand β) ↔
      ∃ act ∈ N.transition α.state (readInput w α.inputHead.val) (α.tape α.workHead),
        β.state = act.state ∧
        β.inputHead.val = min (act.inputMove.apply α.inputHead.val) (w.length + 1) ∧
        β.workHead.val = act.workMove.apply α.workHead.val ∧
        ∀ j : Fin L, β.tape j = if j = α.workHead then act.write else α.tape j := by
  have ht : (expand α).tape (expand α).workHead = α.tape α.workHead := by
    simp [expand]
  unfold Machine.Step
  rw [ht]
  refine exists_congr fun act => and_congr_right fun _ => ?_
  simp only [expand, Machine.execute, Configuration.mk.injEq]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · intro h j
    have := congrFun h j.val
    simpa [Function.update_apply, Fin.ext_iff] using this
  · intro h
    funext j
    by_cases hj : j < L
    · simp [hj, h ⟨j, hj⟩, Function.update_apply, Fin.ext_iff]
    · have : j ≠ α.workHead.val := by
        have := α.workHead.isLt
        omega
      simp [hj, this]

/-- The encoding of a configuration, read at a position `j < L` with any value `d` beyond its
end, holds the work symbol of the work cell `j`, the control state exactly if the work head is
at `j`, and the mark of the input head exactly if the input head is at `j`. -/
theorem getD_enc {n L : ℕ} (α : Config N n L) (d : Sym N) (j : ℕ) (hj : j < L) :
    ((enc α).getD j d).work = α.tape ⟨j, hj⟩ ∧
      ((enc α).getD j d).head = (if j = α.workHead.val then some α.state else none) ∧
      ((enc α).getD j d).inHead = decide (j = α.inputHead.val) := by
  rw [List.getD_eq_getElem _ _ (hj.trans_eq (length_enc α).symm), getElem_enc]
  exact ⟨rfl, rfl, rfl⟩

/-- Two tracks that agree, on the cells `0, …, L - 1`, with the encodings of two configurations
`α` and `β` with `L` work cells have the description by positions `StepPos` over the input
track of `w` exactly when `β` stands for a successor of the configuration that `α` stands
for. -/
theorem stepPos_iff_step (w : Word) (L : ℕ) (hL : w.length + 2 ≤ L)
    (α β : Config N w.length L) (a b : ℕ → Sym N)
    (ha : ∀ (j : ℕ) (hj : j < L), (a j).work = α.tape ⟨j, hj⟩ ∧
      (a j).head = (if j = α.workHead.val then some α.state else none) ∧
      (a j).inHead = decide (j = α.inputHead.val))
    (hb : ∀ (j : ℕ) (hj : j < L), (b j).work = β.tape ⟨j, hj⟩ ∧
      (b j).head = (if j = β.workHead.val then some β.state else none) ∧
      (b j).inHead = decide (j = β.inputHead.val)) :
    StepPos (inputAt w) a b L ↔ N.Step w (expand α) (expand β) := by
  rw [step_expand_iff]
  constructor
  · rintro ⟨P, P', i, H, H', q, q', act, ⟨hP, hP', hma, hmb, hI⟩, ⟨hH, hH', hha, hhb, hw⟩,
      hact, hq, hg, hm, hmw⟩
    obtain rfl : P = α.inputHead.val := by
      have := hma P hP
      rw [(ha P hP).2.2] at this
      simpa using this
    obtain rfl : P' = β.inputHead.val := by
      have := hmb P' hP'
      rw [(hb P' hP').2.2] at this
      simpa using this
    obtain ⟨rfl, rfl⟩ : H = α.workHead.val ∧ q = α.state := by
      have := hha H hH
      rw [(ha H hH).2.1, if_pos rfl] at this
      split_ifs at this with h
      exact ⟨h, (Option.some.inj this).symm⟩
    obtain ⟨rfl, rfl⟩ : H' = β.workHead.val ∧ q' = β.state := by
      have := hhb H' hH'
      rw [(hb H' hH').2.1, if_pos rfl] at this
      split_ifs at this with h
      exact ⟨h, (Option.some.inj this).symm⟩
    obtain rfl : i = readInput w α.inputHead.val := by
      simpa [inputAt, α.inputHead.isLt] using hI.symm
    rw [(ha _ hH).1] at hact
    rw [(hb _ hH).1] at hg
    refine ⟨act, hact, hq.symm, (moved_effI_iff w _ _ _ α.inputHead.isLt).mp hm,
      (moved_effW_iff _ _ _).mp hmw, fun j => ?_⟩
    by_cases hj : j = α.workHead
    · rw [if_pos hj, hg, hj]
    · have := hw j.val j.isLt fun h => hj (Fin.ext h)
      rw [(ha _ j.isLt).1, (hb _ j.isLt).1] at this
      rw [if_neg hj, this]
  · rintro ⟨act, hact, hq, hih, hwh, htape⟩
    have hPL : α.inputHead.val < L := lt_of_lt_of_le α.inputHead.isLt hL
    have hPL' : β.inputHead.val < L := lt_of_lt_of_le β.inputHead.isLt hL
    refine ⟨α.inputHead.val, β.inputHead.val, readInput w α.inputHead.val, α.workHead.val,
      β.workHead.val, α.state, β.state, act,
      ⟨hPL, hPL', fun j hj => (ha j hj).2.2, fun j hj => (hb j hj).2.2, ?_⟩,
      ⟨α.workHead.isLt, β.workHead.isLt, fun j hj => (ha j hj).2.1, fun j hj => (hb j hj).2.1,
        fun j hj hne => ?_⟩, ?_, hq.symm, ?_, (moved_effI_iff w _ _ _ α.inputHead.isLt).mpr hih,
      (moved_effW_iff _ _ _).mpr hwh⟩
    · simp [inputAt, α.inputHead.isLt]
    · rw [(ha j hj).1, (hb j hj).1, htape, if_neg fun h => hne (congrArg Fin.val h)]
    · rw [(ha _ α.workHead.isLt).1]
      exact hact
    · rw [(hb _ α.workHead.isLt).1, htape, if_pos rfl]

/-- Two tracks of `L` cells that, read as functions of the position, have the description by
positions `StepPos` over the input track of `w` are encodings of configurations with `L` work
cells on inputs of the length of `w`. In particular both marks of the input head are at
positions up to `|w| + 1`. -/
theorem exists_enc_of_stepPos (w : Word) (L : ℕ) (A B : List (Sym N)) (hA : A.length = L)
    (hB : B.length = L) (d : Sym N)
    (h : StepPos (inputAt w) (fun j => A.getD j d) (fun j => B.getD j d) L) :
    ∃ α β : Config N w.length L, A = enc α ∧ B = enc β := by
  obtain ⟨P, P', i, H, H', q, q', act, ⟨hP, hP', hma, hmb, hI⟩, ⟨hH, hH', hha, hhb, hw⟩,
    hact, hq, hg, hm, hmw⟩ := h
  have hP2 : P < w.length + 2 := by
    by_contra hlt
    simp [inputAt, hlt] at hI
  obtain rfl : i = readInput w P := by
    simpa [inputAt, hP2] using hI.symm
  have hP2' : P' < w.length + 2 := by
    have := (moved_effI_iff w _ _ _ hP2).mp hm
    omega
  obtain ⟨α, hα, -⟩ := exists_enc_of_marks (n := w.length) A hA P H hP2 hH q
    (fun j hj => by simpa only [List.getD_eq_getElem _ _ hj] using hma j (hA ▸ hj))
    (fun j hj => by simpa only [List.getD_eq_getElem _ _ hj] using hha j (hA ▸ hj))
  obtain ⟨β, hβ, -⟩ := exists_enc_of_marks (n := w.length) B hB P' H' hP2' hH' q'
    (fun j hj => by simpa only [List.getD_eq_getElem _ _ hj] using hmb j (hB ▸ hj))
    (fun j hj => by simpa only [List.getD_eq_getElem _ _ hj] using hhb j (hB ▸ hj))
  exact ⟨α, β, hα, hβ⟩

end Lax238815Proofs.Alternation.SpaceInTime
