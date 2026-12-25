import Lax238815Proofs.TimeToTiling.System
import Lax434930Proofs.SpaceSemantics

/-!
# From a tiling to an accepting run

Let `t` be a tiling of the square grid of side `m` for the tiling system of a machine, with
the initial condition `mark w`. We assume that the input with its two endmarkers fits in a
row (`|w| + 1 < m`) and that every run of the machine on `w` has fewer than `m - 2` steps.
Then the machine accepts `w` (`accepts_of_tiling`).

The bottom row of `t` is the input tape. By induction on `j`, either the machine accepts
`w`, or the row `j + 1` is the row of a configuration that the machine reaches in `j` steps:
the tiles on the columns of the two heads of that row give the scanned symbols, a row
without an action is an accepting terminal configuration, and a row with an action
determines the row above it, which is the row of the successor configuration. In this
argument the heads are inside the grid: the work head moves by at most one cell in a step,
and the input head stays inside the input and its endmarkers, which fit in a row by the
first assumption. By the second assumption, no configuration is reached in `m - 2` steps,
so the induction meets a row without an action below the top row `m - 1`.
-/

namespace Lax238815Proofs.TimeToTiling

open Lax434930.PolynomialTime Lax434930.SpaceMachines Lax238815.BoundedTiling
open Lax434930Proofs

variable {M : Machine} {w : Word} {m : ℕ}

/-- There is a tile of a configuration; one is needed as a value outside the grid. -/
instance : Nonempty (RunTile M.Γ M.Q) :=
  ⟨⟨.leftEnd, M.blank, .here, .here, M.start, .leftEnd, M.blank, none⟩⟩

/-! ### Rows of tiles -/

/-- Every tile of a row of at least two tiles that satisfies the horizontal constraints
satisfies the local condition. -/
theorem ok_of_chain {d : ℕ → RunTile M.Γ M.Q} (hm : 2 ≤ m)
    (hH : ∀ i, i + 1 < m → HRun M (d i) (d (i + 1))) : ∀ i, i < m → Ok M (d i) := by
  intro i hi
  by_cases h : i + 1 < m
  · exact (hH i h).1
  · have := (hH (i - 1) (by omega)).2.1
    rwa [show i - 1 + 1 = i by omega] at this

/-- The data of the step are constant along a row that satisfies the horizontal
constraints. -/
theorem glob_of_chain {d : ℕ → RunTile M.Γ M.Q}
    (hH : ∀ i, i + 1 < m → HRun M (d i) (d (i + 1))) :
    ∀ i, i < m → (d i).st = (d 0).st ∧ (d i).seenIn = (d 0).seenIn ∧
      (d i).seenWork = (d 0).seenWork ∧ (d i).act = (d 0).act := by
  intro i
  induction i with
  | zero => exact fun _ => ⟨rfl, rfl, rfl, rfl⟩
  | succ i ih =>
    intro hi
    obtain ⟨h1, h2, h3, h4⟩ := ih (by omega)
    obtain ⟨-, -, g1, g2, g3, g4, -⟩ := hH i hi
    exact ⟨g1.trans h1, g2.trans h2, g3.trans h3, g4.trans h4⟩

/-- A row that satisfies the horizontal constraints and whose tiles satisfy the vertical
constraint above the symbols of the input tape is the row of the initial configuration. -/
theorem row_init {d : ℕ → RunTile M.Γ M.Q}
    (hH : ∀ i, i + 1 < m → HRun M (d i) (d (i + 1)))
    (hV : ∀ i, i < m → VInit M (readInput w i) (d i)) :
    ∀ i, i < m → d i = rowTile w M.initial (d 0).seenIn (d 0).seenWork (d 0).act i := by
  intro i hi
  obtain ⟨h1, h2, h3, h4, h5⟩ := hV i hi
  obtain ⟨-, g2, g3, g4⟩ := glob_of_chain hH i hi
  have hpos : (d i).wpos = pos i 0 ∧ (d i).ipos = pos i 0 := by
    by_cases h0 : i = 0
    · subst h0
      rw [pos_self]
      exact h4 (readInput_eq_leftEnd.2 rfl)
    · rw [pos_eq_after.2 (Nat.pos_of_ne_zero h0)]
      exact h5 fun h => h0 (readInput_eq_leftEnd.1 h)
  exact RunTile.ext h1 h2 hpos.1 hpos.2 h3 g2 g3 g4

/-- A row that satisfies the horizontal constraints and whose tiles satisfy the vertical
constraint above the tiles of the row of a configuration with an action is the row of the
configuration that results from the action. It is assumed that the lower row carries the
input symbol scanned in its configuration, that both heads of this configuration and the
work head after the action are on columns of the grid, that the input head is inside the
input and its endmarkers, and that the input with its endmarkers fits in a row. -/
theorem row_step {d : ℕ → RunTile M.Γ M.Q} {c : M.Config} {si : InputSymbol} {sw : M.Γ}
    {a : Action M.Γ M.Q} (hH : ∀ i, i + 1 < m → HRun M (d i) (d (i + 1)))
    (hV : ∀ i, i < m → VRun M (rowTile w c si sw (some a) i) (d i))
    (hsi : si = readInput w c.inputHead) (hw : c.workHead < m)
    (hw' : a.workMove.apply c.workHead < m) (hi : c.inputHead < m)
    (hi' : c.inputHead ≤ w.length + 1) (hm : w.length + 1 < m) :
    ∀ i, i < m →
      d i = rowTile w (M.execute w c a) (d 0).seenIn (d 0).seenWork (d 0).act i := by
  have hV' : ∀ i, i < m → (d i).inp = readInput w i ∧ (d i).st = a.state ∧
      (pos i c.workHead = .here → (d i).sym = a.write) ∧
      (pos i c.workHead ≠ .here → (d i).sym = c.tape i) ∧
      Pos.Next a.workMove (readInput w i = .leftEnd) (pos i c.workHead) (d i).wpos ∧
      Pos.Next (effMove a.inputMove si) False (pos i c.inputHead) (d i).ipos :=
    fun i hi => hV i hi
  have happly : (effMove a.inputMove si).apply c.inputHead =
      min (a.inputMove.apply c.inputHead) (w.length + 1) := by
    rw [hsi, effMove_apply w a.inputMove hi']
  have hwpos := next_row (f := fun i => (d i).wpos) (first := fun i => readInput w i = .leftEnd)
    (fun i hi => (hH i hi).2.2.2.2.2.2.1) (fun i hi => (hV' i hi).2.2.2.2.1) hw hw'
    (fun _ => readInput_eq_leftEnd)
  have hipos := next_row (f := fun i => (d i).ipos) (first := fun _ => False)
    (fun i hi => (hH i hi).2.2.2.2.2.2.2) (fun i hi => (hV' i hi).2.2.2.2.2) hi
    (by rw [happly]; exact lt_of_le_of_lt (min_le_right _ _) hm)
    (fun hl => ⟨False.elim, fun h0 =>
      effMove_eq_left hl (by rw [hsi, readInput_eq_leftEnd]; exact h0)⟩)
  intro i hi
  obtain ⟨h1, h2, h3, h4, -⟩ := hV' i hi
  obtain ⟨-, g2, g3, g4⟩ := glob_of_chain hH i hi
  refine RunTile.ext h1 ?_ (hwpos i hi) ?_ h2 g2 g3 g4
  · change (d i).sym = Function.update c.tape c.workHead a.write i
    by_cases hc : i = c.workHead
    · rw [hc, Function.update_self, ← hc]
      exact h3 (pos_eq_here.2 hc)
    · rw [Function.update_of_ne hc]
      exact h4 fun h => hc (pos_eq_here.1 h)
  · change (d i).ipos = pos i (min (a.inputMove.apply c.inputHead) (w.length + 1))
    rw [← happly]
    exact hipos i hi

/-- In the row of a configuration whose heads are on columns of the grid, if all tiles
satisfy the local condition, then the scanned symbols are those of the configuration and
the action obeys the transition table. -/
theorem row_head {c : M.Config} {si : InputSymbol} {sw : M.Γ} {act : Option (Action M.Γ M.Q)}
    (hok : ∀ i, i < m → Ok M (rowTile w c si sw act i)) (hw : c.workHead < m)
    (hi : c.inputHead < m) :
    si = readInput w c.inputHead ∧ sw = c.tape c.workHead ∧
      (∀ a, act = some a → a ∈ M.transition c.state si sw) ∧
      (act = none → M.transition c.state si sw = ∅ ∧ M.accept c.state = true) :=
  ⟨(hok _ hi).1 (pos_self _), (hok _ hw).2.1 (pos_self _), (hok _ hi).2.2.1, (hok _ hi).2.2.2⟩

/-! ### Rows of a tiling -/

/-- The row `j` of `t`, on the columns of the grid of side `m`, is the row of the
configuration `c` on the input `w`, with some scanned symbols and some action. -/
def Encodes (w : Word) (m : ℕ) (t : ℕ → ℕ → Tile M.Γ M.Q) (j : ℕ) (c : M.Config) : Prop :=
  ∃ si sw act, ∀ i, i < m → t i j = .run (rowTile w c si sw act i)

variable {t : ℕ → ℕ → Tile M.Γ M.Q}

/-- In a tiling, a row above another row of the grid consists of tiles of configurations. -/
theorem exists_upper (ht : (system M).Tiles m t) {j : ℕ} (hj : j + 1 < m) :
    ∃ d : ℕ → RunTile M.Γ M.Q, ∀ i, i < m → t i (j + 1) = .run (d i) := by
  have : ∀ i, ∃ r : RunTile M.Γ M.Q, i < m → t i (j + 1) = .run r := by
    intro i
    by_cases hi : i < m
    · cases h : t i (j + 1) with
      | init b =>
        have := ht.2 i j hi hj
        rw [h] at this
        exact absurd this (V_init _ _)
      | run r => exact ⟨r, fun _ => rfl⟩
    · exact ⟨Classical.arbitrary _, fun h => absurd h hi⟩
  choose d hd using this
  exact ⟨d, hd⟩

/-- In a tiling, a row of the grid that consists of tiles of configurations satisfies the
horizontal constraints on such tiles. -/
theorem hRun_of_tiles (ht : (system M).Tiles m t) {j : ℕ} (hj : j < m)
    {d : ℕ → RunTile M.Γ M.Q} (hd : ∀ i, i < m → t i j = .run (d i)) :
    ∀ i, i + 1 < m → HRun M (d i) (d (i + 1)) := by
  intro i hi
  have := ht.1 i j hi hj
  rw [hd i (by omega), hd (i + 1) hi] at this
  exact this

/-- The bottom row of a tiling with the initial condition `mark w` is the input tape. -/
theorem row_zero (ht : (system M).Tiles m t) (hinit : Initial t (mark M.Γ M.Q w)) :
    ∀ i, i < m → t i 0 = .init (readInput w i) := by
  intro i
  induction i with
  | zero =>
    intro _
    rw [hinit 0 (by simp), mark_getElem]
  | succ i ih =>
    intro hi
    by_cases hlt : i + 1 < w.length + 2
    · rw [hinit (i + 1) (by simpa using hlt), mark_getElem]
    · have h1 := ht.1 i 0 hi (by omega)
      have h2 : readInput w i = .rightEnd := readInput_eq_rightEnd.2 (by omega)
      have h3 : readInput w (i + 1) = .rightEnd := readInput_eq_rightEnd.2 (by omega)
      rw [ih (by omega), h2] at h1
      rw [h3]
      cases h : t (i + 1) 0 with
      | init b =>
        rw [h] at h1
        rw [(H_init_init (M := M) _ b).1 h1 rfl]
      | run r =>
        rw [h] at h1
        exact absurd h1 (H_init_run (M := M) .rightEnd r)

/-- In a tiling of a grid of side at least two whose bottom row is the input tape, the row
above the bottom row is the row of the initial configuration. -/
theorem row_one (ht : (system M).Tiles m t) (hm : 2 ≤ m)
    (h0 : ∀ i, i < m → t i 0 = .init (readInput w i)) : Encodes w m t 1 M.initial := by
  obtain ⟨d, hd⟩ := exists_upper ht (j := 0) (by omega)
  have hH := hRun_of_tiles ht (by omega) hd
  have hV : ∀ i, i < m → VInit M (readInput w i) (d i) := by
    intro i hi
    have := ht.2 i 0 hi (by omega)
    rw [h0 i hi, hd i hi] at this
    exact this
  exact ⟨_, _, _, fun i hi => by rw [hd i hi, row_init hH hV i hi]⟩

/-- In a tiling of a grid in which the input with its endmarkers fits in a row: if the row
`j + 1` is the row of a configuration reached by a run of `j` steps and the row `j + 2` is
in the grid, then the machine accepts or the row `j + 2` is the row of a configuration
reached by a run of `j + 1` steps. -/
theorem row_succ (ht : (system M).Tiles m t) (hm : w.length + 1 < m) {j : ℕ} (hj : j + 2 < m)
    {c : M.Config} (hrun : M.Run w j c) (henc : Encodes w m t (j + 1) c) :
    M.Accepts w ∨ ∃ c', M.Run w (j + 1) c' ∧ Encodes w m t (j + 2) c' := by
  obtain ⟨si, sw, act, hrow⟩ := henc
  have hw : c.workHead < m := lt_of_le_of_lt (SpaceSemantics.workHead_le_time hrun) (by omega)
  have hi' := SpaceSemantics.inputHead_le hrun
  have hi : c.inputHead < m := lt_of_le_of_lt hi' hm
  have hH := hRun_of_tiles ht (by omega) hrow
  obtain ⟨hsi, hsw, hact, hnone⟩ := row_head (ok_of_chain (by omega) hH) hw hi
  cases act with
  | none =>
    obtain ⟨hempty, hacc⟩ := hnone rfl
    rw [hsi, hsw] at hempty
    exact Or.inl ⟨j, c, hrun, (terminal_iff c).2 hempty, hacc⟩
  | some a =>
    have ha := hact a rfl
    rw [hsi, hsw] at ha
    have hrun' : M.Run w (j + 1) (M.execute w c a) := .succ hrun ⟨a, ha, rfl⟩
    have hw' : a.workMove.apply c.workHead < m :=
      lt_of_le_of_lt (SpaceSemantics.workHead_le_time hrun') (by omega)
    obtain ⟨d, hd⟩ := exists_upper ht (j := j + 1) hj
    have hH' := hRun_of_tiles ht hj hd
    have hV : ∀ i, i < m → VRun M (rowTile w c si sw (some a) i) (d i) := by
      intro i hi
      have := ht.2 i (j + 1) hi hj
      rw [hrow i hi, hd i hi] at this
      exact this
    exact Or.inr ⟨_, hrun', _, _, _, fun i hi => by
      rw [hd i hi, row_step hH' hV hsi hw hw' ‹c.inputHead < m› hi' hm i hi]⟩

/-- If the grid of side `m` has a tiling with the initial condition `mark w`, the input with
its endmarkers fits in a row (`|w| + 1 < m`) and every run on `w` has fewer than `m - 2`
steps, then the machine accepts `w`. -/
theorem accepts_of_tiling (ht : (system M).Tiles m t) (hinit : Initial t (mark M.Γ M.Q w))
    (hm : w.length + 1 < m) (hbound : ∀ n c, M.Run w n c → n + 2 < m) : M.Accepts w := by
  have hm2 : 2 < m := hbound 0 _ .zero
  have key : ∀ j, j + 1 < m → M.Accepts w ∨ ∃ c, M.Run w j c ∧ Encodes w m t (j + 1) c := by
    intro j
    induction j with
    | zero =>
      exact fun _ => Or.inr ⟨_, .zero, row_one ht (by omega) (row_zero ht hinit)⟩
    | succ j ih =>
      intro hj
      rcases ih (by omega) with h | ⟨c, hrun, henc⟩
      · exact Or.inl h
      · exact row_succ ht hm hj hrun henc
  rcases key (m - 2) (by omega) with h | ⟨c, hrun, -⟩
  · exact h
  · have := hbound _ _ hrun
    omega

end Lax238815Proofs.TimeToTiling
