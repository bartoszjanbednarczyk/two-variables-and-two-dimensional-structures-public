import Lax238815Proofs.TimeToTiling.System

/-!
# From an accepting run to a tiling

If the machine accepts the input `w`, then the tiling system of the machine has a tiling
with the initial condition `mark w`: the bottom row is the input, the row `j + 1` is the
configuration after `j` steps of an accepting run, and the rows above the last
configuration repeat it. The same function is a tiling of the square grid of every side.
-/

namespace Lax238815Proofs.TimeToTiling

open Lax434930.PolynomialTime Lax434930.SpaceMachines Lax238815.BoundedTiling

variable {M : Machine} {w : Word}

/-- The tile on the column `i` of the row of the configuration `c`, with the symbols that
are scanned in `c`. -/
def confTile (w : Word) (c : M.Config) (act : Option (Action M.Γ M.Q)) (i : ℕ) :
    RunTile M.Γ M.Q :=
  rowTile w c (readInput w c.inputHead) (c.tape c.workHead) act i

/-- The tiles of the row of a configuration satisfy the local condition, if the action of
the row, when it has one, is available at the configuration, and the row has no action only
if no action is available at the configuration and its state is accepting. -/
theorem ok_confTile (c : M.Config) (act : Option (Action M.Γ M.Q)) (i : ℕ)
    (hact : ∀ a, act = some a →
      a ∈ M.transition c.state (readInput w c.inputHead) (c.tape c.workHead))
    (hnone : act = none →
      M.transition c.state (readInput w c.inputHead) (c.tape c.workHead) = ∅ ∧
        M.accept c.state = true) :
    Ok M (confTile w c act i) := by
  refine ⟨fun h => ?_, fun h => ?_, hact, hnone⟩
  · have hi : i = c.inputHead := pos_eq_here.1 h
    change readInput w c.inputHead = readInput w i
    rw [hi]
  · have hi : i = c.workHead := pos_eq_here.1 h
    change c.tape c.workHead = c.tape i
    rw [hi]

/-- Adjacent tiles of the row of a configuration satisfy the horizontal constraint, under the
same two hypotheses on the action of the row as in `ok_confTile`. -/
theorem hRun_confTile (c : M.Config) (act : Option (Action M.Γ M.Q)) (i : ℕ)
    (hact : ∀ a, act = some a →
      a ∈ M.transition c.state (readInput w c.inputHead) (c.tape c.workHead))
    (hnone : act = none →
      M.transition c.state (readInput w c.inputHead) (c.tape c.workHead) = ∅ ∧
        M.accept c.state = true) :
    HRun M (confTile w c act i) (confTile w c act (i + 1)) :=
  ⟨ok_confTile c act i hact hnone, ok_confTile c act (i + 1) hact hnone, rfl, rfl, rfl, rfl,
    adj_pos _ _, adj_pos _ _⟩

/-- The tiles of the row of the initial configuration satisfy the vertical constraint above
the input symbols. -/
theorem vInit_confTile (act : Option (Action M.Γ M.Q)) (i : ℕ) :
    VInit M (readInput w i) (confTile w M.initial act i) := by
  refine ⟨rfl, rfl, rfl, fun h => ?_, fun h => ?_⟩
  · have hi : i = 0 := readInput_eq_leftEnd.1 h
    subst hi
    exact ⟨pos_self 0, pos_self 0⟩
  · have hi : 0 < i := Nat.pos_of_ne_zero fun h0 => h (readInput_eq_leftEnd.2 h0)
    exact ⟨pos_eq_after.2 hi, pos_eq_after.2 hi⟩

/-- The tiles of the row of the configuration that results from an action satisfy the
vertical constraint above the tiles of the row of the configuration with this action, if the
input head of the configuration is inside the input and its endmarkers. -/
theorem vRun_confTile (c : M.Config) (a : Action M.Γ M.Q) (act : Option (Action M.Γ M.Q))
    (i : ℕ) (hc : c.inputHead ≤ w.length + 1) :
    VRun M (confTile w c (some a) i) (confTile w (M.execute w c a) act i) := by
  refine ⟨rfl, rfl, fun h => ?_, fun h => ?_, ?_, ?_⟩
  · have hi : i = c.workHead := pos_eq_here.1 h
    change Function.update c.tape c.workHead a.write i = a.write
    rw [hi, Function.update_self]
  · have hi : i ≠ c.workHead := fun hi => h (pos_eq_here.2 hi)
    change Function.update c.tape c.workHead a.write i = c.tape i
    rw [Function.update_of_ne hi]
  · refine next_pos a.workMove _ i c.workHead fun _ hi => ?_
    change readInput w i = .leftEnd ↔ c.workHead = 0
    rw [readInput_eq_leftEnd, hi]
  · change Pos.Next (effMove a.inputMove (readInput w c.inputHead)) False (pos i c.inputHead)
      (pos i (min (a.inputMove.apply c.inputHead) (w.length + 1)))
    rw [← effMove_apply w a.inputMove hc]
    refine next_pos _ False i c.inputHead fun hl _ => ⟨False.elim, fun h0 => ?_⟩
    exact effMove_eq_left hl (readInput_eq_leftEnd.2 h0)

/-- The tiling of a run with the configurations `cs 0, …, cs n` and the actions
`as 0, …, as (n - 1)`. -/
def tiling (w : Word) (n : ℕ) (cs : ℕ → M.Config) (as : ℕ → Action M.Γ M.Q) :
    ℕ → ℕ → Tile M.Γ M.Q
  | i, 0 => .init (readInput w i)
  | i, j + 1 => .run (confTile w (cs (min j n)) (if j < n then some (as j) else none) i)

/-- If the machine accepts `w`, some function is a tiling of every square grid and has the
initial condition `mark w`. -/
theorem exists_tiling (h : M.Accepts w) :
    ∃ t : ℕ → ℕ → Tile M.Γ M.Q, (∀ m, (system M).Tiles m t) ∧ Initial t (mark M.Γ M.Q w) := by
  obtain ⟨n, c, hrun, hterm, hacc⟩ := h
  obtain ⟨cs, as, h0, hn, hstep⟩ := exists_trace hrun
  have hhead : ∀ k, k ≤ n → (cs k).inputHead ≤ w.length + 1 := by
    intro k hk
    cases k with
    | zero =>
      rw [h0]
      exact Nat.zero_le _
    | succ k =>
      rw [(hstep k (by omega)).2]
      exact execute_inputHead_le _ _
  refine ⟨tiling w n cs as, fun m => ⟨fun i j _ _ => ?_, fun i j _ _ => ?_⟩, fun i hi => ?_⟩
  · cases j with
    | zero =>
      change readInput w i = .rightEnd → readInput w (i + 1) = .rightEnd
      rw [readInput_eq_rightEnd, readInput_eq_rightEnd]
      omega
    | succ j =>
      refine hRun_confTile _ _ i (fun a ha => ?_) (fun ha => ?_)
      · by_cases hj : j < n
        · rw [if_pos hj, Option.some.injEq] at ha
          rw [min_eq_left hj.le, ← ha]
          exact (hstep j hj).1
        · rw [if_neg hj] at ha
          exact absurd ha (by simp)
      · by_cases hj : j < n
        · rw [if_pos hj] at ha
          exact absurd ha (by simp)
        · rw [min_eq_right (not_lt.1 hj), hn]
          exact ⟨(terminal_iff c).1 hterm, hacc⟩
  · cases j with
    | zero =>
      change VInit M (readInput w i) (confTile w (cs (min 0 n)) _ i)
      rw [Nat.zero_min, h0]
      exact vInit_confTile _ i
    | succ j =>
      change VRun M (confTile w (cs (min j n)) (if j < n then some (as j) else none) i)
        (confTile w (cs (min (j + 1) n)) (if j + 1 < n then some (as (j + 1)) else none) i)
      by_cases hj : j < n
      · rw [if_pos hj, min_eq_left hj.le, min_eq_left (Nat.succ_le_of_lt hj), (hstep j hj).2]
        exact vRun_confTile _ _ _ i (hhead j hj.le)
      · rw [if_neg hj, if_neg (by omega), min_eq_right (not_lt.1 hj), min_eq_right (by omega)]
        change _ = _
        rfl
  · rw [mark_getElem]
    rfl

end Lax238815Proofs.TimeToTiling
