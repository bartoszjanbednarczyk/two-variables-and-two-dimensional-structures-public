import Lax238815Proofs.Alternation.SpaceInTime.StepCheck.InputHead

/-!
# The automaton for the work head

The automaton for the work head ends in a state `done q g g' q' m z` exactly when each of the
two tracks has a control state on exactly one cell, the state `q` of the source on a cell `P`
and the state `q'` of the target on a cell `P'` that differs from `P` by the move `m`, the work
symbols of the two tracks agree on all cells other than `P`, the work symbols on the cell `P`
are `g` on the source and `g'` on the target, and `z` tells whether `P` is the first cell.

As for the input head, one direction is an invariant of the states of the automaton and the
other follows the run.
-/

namespace Lax238815Proofs.Alternation.SpaceInTime

open Lax434930.SpaceMachines Lax434930.PolynomialTime

variable {N : Machine}

/-- What a state of the automaton for the work head tells about the cells `0, …, k - 1`. In the
initial state no cell has a control state and the work symbols of the two tracks agree. In
`betaFirst q'` the only control state is `q'`, on the last cell of the target, and the work
symbols agree. In `alphaFirst q g g' z` the only control state is `q`, on the last cell of the
source, the work symbols agree on the other cells, the last cell has the work symbols `g` on the
source and `g'` on the target, and `z` tells whether it is the first cell. In
`done q g g' q' m z` each track has exactly one control state, `q` on a cell `P` of the source
and `q'` on a cell `P'` of the target, the two positions differ by the move `m`, the work
symbols agree on the cells other than `P`, the cell `P` has the work symbols `g` on the source
and `g'` on the target, and `z` tells whether `P` is the first cell. The failure state tells
nothing. -/
def WHInv (a b : ℕ → Sym N) (k : ℕ) : WHState N → Prop
  | .start => ∀ j < k, (a j).head = none ∧ (b j).head = none ∧ (a j).work = (b j).work
  | .betaFirst q' => ∃ k', k = k' + 1 ∧ (∀ j < k, (a j).head = none) ∧
      (∀ j < k, (b j).head = if j = k' then some q' else none) ∧
      (∀ j < k, (a j).work = (b j).work)
  | .alphaFirst q g g' z => ∃ k', k = k' + 1 ∧
      (∀ j < k, (a j).head = if j = k' then some q else none) ∧
      (∀ j < k, (b j).head = none) ∧ (∀ j < k, j ≠ k' → (a j).work = (b j).work) ∧
      g = (a k').work ∧ g' = (b k').work ∧ z = decide (k' = 0)
  | .done q g g' q' m z => ∃ P P', P < k ∧ P' < k ∧
      (∀ j < k, (a j).head = if j = P then some q else none) ∧
      (∀ j < k, (b j).head = if j = P' then some q' else none) ∧
      (∀ j < k, j ≠ P → (a j).work = (b j).work) ∧
      g = (a P).work ∧ g' = (b P).work ∧ z = decide (P = 0) ∧ Moved m P P'
  | .fail => True

/-- If a state describes the cells `0, …, k - 1`, then the state that the automaton for the work
head reaches from it on the cell `k` describes the cells `0, …, k`. -/
theorem whInv_step [DecidableEq N.Γ] (a b : ℕ → Sym N) (k : ℕ) (s : WHState N)
    (h : WHInv a b k s) : WHInv a b (k + 1) (whStep s (decide (k = 0)) (a k) (b k)) := by
  cases s with
  | start =>
    simp only [WHInv] at h
    cases ha : (a k).head <;> cases hb : (b k).head <;> simp only [whStep, ha, hb]
    · split
      · simp only [WHInv]
        grind
      · trivial
    · split
      · simp only [WHInv]
        exact ⟨k, rfl, by grind, by grind, by grind⟩
      · trivial
    · simp only [WHInv]
      exact ⟨k, rfl, by grind, by grind, by grind, rfl, rfl, rfl⟩
    · simp only [WHInv]
      exact ⟨k, k, by omega, by omega, by grind, by grind, by grind, rfl, rfl, rfl, rfl⟩
  | betaFirst q' =>
    obtain ⟨k', rfl, h1, h2, h3⟩ := h
    cases ha : (a (k' + 1)).head <;> cases hb : (b (k' + 1)).head <;>
      simp only [whStep, ha, hb, WHInv]
    exact ⟨k' + 1, k', by omega, by omega, by grind, by grind, by grind, rfl, rfl, by simp,
      rfl⟩
  | alphaFirst q g g' z =>
    obtain ⟨k', rfl, h1, h2, h3, rfl, rfl, rfl⟩ := h
    cases ha : (a (k' + 1)).head <;> cases hb : (b (k' + 1)).head <;>
      simp only [whStep, ha, hb] <;> try (simp only [WHInv]; done)
    split
    · simp only [WHInv]
      exact ⟨k', k' + 1, by omega, by omega, by grind, by grind, by grind, rfl, rfl, rfl, rfl⟩
    · trivial
  | done q g g' q' m z =>
    obtain ⟨P, P', hP, hP', h1, h2, h3, rfl, rfl, rfl, h4⟩ := h
    cases ha : (a k).head <;> cases hb : (b k).head <;>
      simp only [whStep, ha, hb] <;> try (simp only [WHInv]; done)
    split
    · simp only [WHInv]
      exact ⟨P, P', by omega, by omega, by grind, by grind, by grind, rfl, rfl, rfl, h4⟩
    · trivial
  | fail => simp only [whStep, WHInv]

/-- The state of the automaton for the work head after the cells `0, …, k - 1` describes these
cells. -/
theorem whInv_seq [DecidableEq N.Γ] (a b : ℕ → Sym N) (k : ℕ) :
    WHInv a b k (whSeq a b k) := by
  induction k with
  | zero => simp [whSeq, WHInv]
  | succ k ih => exact whInv_step a b k _ ih

/-- As long as no cell has a control state and the work symbols of the two tracks agree, the
automaton for the work head stays in its initial state. -/
theorem whSeq_start [DecidableEq N.Γ] (a b : ℕ → Sym N) (k : ℕ)
    (h : ∀ j < k, (a j).head = none ∧ (b j).head = none ∧ (a j).work = (b j).work) :
    whSeq a b k = .start := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp [whSeq, ih fun j hj => h j (by omega), h k (by omega), whStep]

/-- Once the automaton for the work head is in a state `done …`, it stays there as long as no
further cell has a control state and the work symbols of the two tracks agree. -/
theorem whSeq_done_of_le [DecidableEq N.Γ] (a b : ℕ → Sym N) {k k' : ℕ}
    (hk : k ≤ k') {q q' : N.Q} {g g' : N.Γ} {m : Move} {z : Bool}
    (hd : whSeq a b k = .done q g g' q' m z)
    (h : ∀ j, k ≤ j → j < k' → (a j).head = none ∧ (b j).head = none ∧
      (a j).work = (b j).work) :
    whSeq a b k' = .done q g g' q' m z := by
  induction k', hk using Nat.le_induction with
  | base => exact hd
  | succ k' hk ih =>
    simp [whSeq, ih fun j h1 h2 => h j h1 (by omega), h k' hk (by omega), whStep]

/-- If among the cells `0, …, L - 1` the source has a control state exactly on the cell `P`,
namely `q`, the target exactly on the cell `P'`, namely `q'`, the positions `P` and `P'` differ
by the move `m`, and the work symbols of the two tracks agree on the cells other than `P`, then
the automaton for the work head ends in the state `done` that records `q`, the two work symbols
on the cell `P`, `q'`, the move `m` and whether `P` is the first cell. -/
theorem whSeq_done [DecidableEq N.Γ] (a b : ℕ → Sym N) (L P P' : ℕ)
    (hP : P < L) (hP' : P' < L) {q q' : N.Q}
    (ha : ∀ j < L, (a j).head = if j = P then some q else none)
    (hb : ∀ j < L, (b j).head = if j = P' then some q' else none)
    (hw : ∀ j < L, j ≠ P → (a j).work = (b j).work) {m : Move}
    (hm : Moved m P P') :
    whSeq a b L = .done q (a P).work (b P).work q' m (decide (P = 0)) := by
  cases m with
  | stay =>
    obtain rfl : P' = P := hm
    refine whSeq_done_of_le a b (k := P' + 1) (by omega) ?_ (by grind)
    simp [whSeq, whSeq_start a b P' (by grind), ha P' hP, hb P' hP, whStep]
  | left =>
    obtain rfl : P' + 1 = P := hm
    refine whSeq_done_of_le a b (k := P' + 2) (by omega) ?_ (by grind)
    simp [whSeq, whSeq_start a b P' (by grind), ha P' hP', hb P' hP', ha (P' + 1) hP,
      hb (P' + 1) hP, hw P' hP', whStep]
  | right =>
    obtain rfl : P' = P + 1 := hm
    refine whSeq_done_of_le a b (k := P + 2) (by omega) ?_ (by grind)
    simp [whSeq, whSeq_start a b P (by grind), ha P hP, hb P hP, ha (P + 1) hP',
      hb (P + 1) hP', hw (P + 1) hP', whStep]

/-- The automaton for the work head ends in the state `done q g g' q' m z` exactly when, among
the cells `0, …, L - 1`, the source has a control state exactly on a cell `P`, namely `q`, the
target exactly on a cell `P'`, namely `q'`, the positions `P` and `P'` differ by the move `m`,
the work symbols of the two tracks agree on the cells other than `P`, the cell `P` has the work
symbols `g` on the source and `g'` on the target, and `z` tells whether `P` is the first
cell. -/
theorem whSeq_eq_done_iff [DecidableEq N.Γ] (a b : ℕ → Sym N) (L : ℕ) (q : N.Q) (g g' : N.Γ)
    (q' : N.Q) (m : Move) (z : Bool) :
    whSeq a b L = .done q g g' q' m z ↔
      ∃ P P', P < L ∧ P' < L ∧
        (∀ j < L, (a j).head = if j = P then some q else none) ∧
        (∀ j < L, (b j).head = if j = P' then some q' else none) ∧
        (∀ j < L, j ≠ P → (a j).work = (b j).work) ∧
        g = (a P).work ∧ g' = (b P).work ∧ z = decide (P = 0) ∧ Moved m P P' := by
  constructor
  · intro h
    have := whInv_seq a b L
    rwa [h] at this
  · rintro ⟨P, P', hP, hP', ha, hb, hw, rfl, rfl, rfl, hm⟩
    exact whSeq_done a b L P P' hP hP' ha hb hw hm

end Lax238815Proofs.Alternation.SpaceInTime
