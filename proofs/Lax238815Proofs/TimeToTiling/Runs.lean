import Lax238815.DecisionProblems

/-!
# Facts about runs of machines used by the tiling

The input symbols at the ends of the input, the effective move of the input head (the
clipping at the two endmarkers depends only on the scanned symbol), the position of the input
head after an action, terminal configurations, and the sequence of configurations and
actions of a run.

The bounds on the two heads along a run are `inputHead_le` and `workHead_le_time` of
lax-434930 (`Lax434930Proofs.SpaceSemantics`).
-/

namespace Lax238815Proofs.TimeToTiling

open Lax434930.PolynomialTime Lax434930.SpaceMachines

/-- The input tape shows the left endmarker exactly at the position `0`. This is the statement
of `read_left` of lax-434930 (`SavitchProofs.InputRoutines`, a module of stack routines that
is not imported here), proved again. -/
theorem readInput_eq_leftEnd {w : Word} {i : ℕ} : readInput w i = .leftEnd ↔ i = 0 := by
  cases i with
  | zero => simp [readInput]
  | succ i =>
    simp only [readInput, Nat.add_eq_zero_iff, one_ne_zero, and_false, iff_false]
    cases w[i]? <;> simp

/-- The input tape shows the right endmarker exactly at the positions from `|w| + 1` on. This
is the statement of `read_right` of lax-434930 (`SavitchProofs.InputRoutines`), proved
again. -/
theorem readInput_eq_rightEnd {w : Word} {i : ℕ} :
    readInput w i = .rightEnd ↔ w.length + 1 ≤ i := by
  cases i with
  | zero => simp [readInput]
  | succ i =>
    simp only [readInput, Nat.add_le_add_iff_right]
    cases h : w[i]? with
    | none => simpa using h
    | some b =>
      have : i < w.length := (List.getElem?_eq_some_iff.1 h).1
      simp only [reduceCtorEq, false_iff, not_le]
      exact this

/-- The input tape shows the `i`-th letter of the input at the position `i + 1`. -/
theorem readInput_succ {w : Word} {i : ℕ} (h : i < w.length) :
    readInput w (i + 1) = .bit w[i] := by
  simp [readInput, List.getElem?_eq_getElem h]

/-- The move of the input head that an action really makes: a move to the left on the left
endmarker and a move to the right on the right endmarker leave the head in place. This is
the function `Lax238815Proofs.Alternation.SpaceInTime.effI`, defined again so that the tiling
does not depend on the modules on alternation. -/
def effMove (mv : Move) (s : InputSymbol) : Move :=
  if (mv = .left ∧ s = .leftEnd) ∨ (mv = .right ∧ s = .rightEnd) then .stay else mv

/-- On positions inside the input and its endmarkers, the clipped move of the input head is
the effective move. -/
theorem effMove_apply (w : Word) (mv : Move) {h : ℕ} (hh : h ≤ w.length + 1) :
    (effMove mv (readInput w h)).apply h = min (mv.apply h) (w.length + 1) := by
  unfold effMove
  simp only [readInput_eq_leftEnd, readInput_eq_rightEnd]
  cases mv <;> simp only [Move.apply, reduceCtorEq, false_and, true_and, false_or, or_false]
  · split_ifs <;> dsimp only <;> omega
  · simp only [if_false]
    omega
  · split_ifs <;> dsimp only <;> omega

/-- An effective move to the left does not happen on the left endmarker. -/
theorem effMove_eq_left {mv : Move} {s : InputSymbol} (h : effMove mv s = .left) :
    s ≠ .leftEnd := by
  intro hs
  subst hs
  cases mv <;> simp [effMove] at h

variable {M : Machine} {w : Word}

/-- The input head of an executed action stays inside the input and its endmarkers. -/
theorem execute_inputHead_le (c : M.Config) (a : Action M.Γ M.Q) :
    (M.execute w c a).inputHead ≤ w.length + 1 :=
  min_le_right _ _

/-- A configuration is terminal exactly if no action is available at it. -/
theorem terminal_iff (c : M.Config) :
    M.Terminal w c ↔
      M.transition c.state (readInput w c.inputHead) (c.tape c.workHead) = ∅ := by
  constructor
  · intro h
    refine Finset.eq_empty_of_forall_notMem fun a ha => ?_
    exact h (M.execute w c a) ⟨a, ha, rfl⟩
  · rintro h d ⟨a, ha, -⟩
    rw [h] at ha
    exact absurd ha (Finset.notMem_empty a)

/-- A run of `n` steps as a sequence of configurations `cs 0, …, cs n`, from the initial
configuration to the last one, and of the actions `as 0, …, as (n - 1)` taken. -/
theorem exists_trace {n : ℕ} {c : M.Config} (h : M.Run w n c) :
    ∃ (cs : ℕ → M.Config) (as : ℕ → Action M.Γ M.Q), cs 0 = M.initial ∧ cs n = c ∧
      ∀ k, k < n →
        as k ∈ M.transition (cs k).state (readInput w (cs k).inputHead)
          ((cs k).tape (cs k).workHead) ∧
        cs (k + 1) = M.execute w (cs k) (as k) := by
  induction h with
  | zero =>
    exact ⟨fun _ => M.initial, fun _ => ⟨M.start, M.blank, .stay, .stay⟩, rfl, rfl,
      fun k hk => absurd hk (Nat.not_lt_zero k)⟩
  | @succ n c d _ hs ih =>
    obtain ⟨cs, as, h0, hn, hstep⟩ := ih
    obtain ⟨a, ha, rfl⟩ := hs
    refine ⟨Function.update cs (n + 1) (M.execute w c a), Function.update as n a, ?_, ?_, ?_⟩
    · rw [Function.update_of_ne (by omega), h0]
    · rw [Function.update_self]
    · intro k hk
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega)]
        exact hstep k hk
      · rw [Function.update_of_ne (by omega), Function.update_self, Function.update_self, hn]
        exact ⟨ha, rfl⟩

end Lax238815Proofs.TimeToTiling
