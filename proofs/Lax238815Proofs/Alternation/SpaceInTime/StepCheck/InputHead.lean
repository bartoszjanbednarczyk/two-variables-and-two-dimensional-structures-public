import Lax238815Proofs.Alternation.SpaceInTime.StepCheck.Sequences

/-!
# The automaton for the input head

The automaton for the input head ends in the state `done i m` exactly when each of the two
tracks carries the mark of the input head on exactly one cell, the cell of the source holds the
input symbol `i`, and the cell of the target is the cell before, the same cell or the cell after
the cell of the source, according to the move `m`.

One direction is an invariant of the states of the automaton: every state other than the
failure state tells where the marks among the cells read so far are. The other direction follows
the run: the automaton waits in its initial state up to the first mark, reaches `done` one or
two cells later and stays there as long as no further mark is read.
-/

namespace Lax238815Proofs.Alternation.SpaceInTime

open Lax434930.SpaceMachines Lax434930.PolynomialTime

/-- A head that was at the position `P` is at the position `P'` after the move `m`: one position
to the left, the same position, or one position to the right. -/
def Moved (m : Move) (P P' : ℕ) : Prop :=
  match m with
  | .left => P' + 1 = P
  | .stay => P' = P
  | .right => P' = P + 1

/-- What a state of the automaton for the input head tells about the marks on the cells
`0, …, k - 1`. In the initial state there is no mark. In `betaFirst` the only mark is the mark
of the target, on the last cell. In `alphaFirst i` the only mark is the mark of the source, on
the last cell, whose input symbol is `i`. In `done i m` each track has exactly one mark, the
cell with the mark of the source holds the input symbol `i`, and the two marked positions
differ by the move `m`. The failure state tells nothing. -/
def IHInv (I : ℕ → Option InputSymbol) (ma mb : ℕ → Bool) (k : ℕ) : IHState → Prop
  | .start => ∀ j < k, ma j = false ∧ mb j = false
  | .betaFirst => ∃ k', k = k' + 1 ∧ (∀ j < k, ma j = false) ∧ (∀ j < k, mb j = decide (j = k'))
  | .alphaFirst i => ∃ k', k = k' + 1 ∧ (∀ j < k, ma j = decide (j = k')) ∧
      (∀ j < k, mb j = false) ∧ I k' = some i
  | .done i m => ∃ P P', P < k ∧ P' < k ∧ (∀ j < k, ma j = decide (j = P)) ∧
      (∀ j < k, mb j = decide (j = P')) ∧ I P = some i ∧ Moved m P P'
  | .fail => True

/-- If a state describes the marks on the cells `0, …, k - 1`, then the state that the automaton
for the input head reaches from it on the cell `k` describes the marks on the cells
`0, …, k`. -/
theorem ihInv_step (I : ℕ → Option InputSymbol) (ma mb : ℕ → Bool) (k : ℕ) (s : IHState)
    (h : IHInv I ma mb k s) : IHInv I ma mb (k + 1) (ihStep s (I k) (ma k) (mb k)) := by
  cases s with
  | start =>
    cases hma : ma k <;> cases hmb : mb k
    · simp only [ihStep, IHInv] at h ⊢
      grind
    · simp only [ihStep, IHInv] at h ⊢
      exact ⟨k, rfl, by grind, by grind⟩
    · cases hI : I k with
      | none => simp [ihStep, IHInv]
      | some i =>
        simp only [ihStep, IHInv] at h ⊢
        exact ⟨k, rfl, by grind, by grind, hI⟩
    · cases hI : I k with
      | none => simp [ihStep, IHInv]
      | some i =>
        simp only [ihStep, IHInv] at h ⊢
        exact ⟨k, k, by omega, by omega, by grind, by grind, hI, rfl⟩
  | betaFirst =>
    obtain ⟨k', rfl, h1, h2⟩ := h
    cases hma : ma (k' + 1) <;> cases hmb : mb (k' + 1) <;> cases hI : I (k' + 1) <;>
      simp only [ihStep, IHInv]
    exact ⟨k' + 1, k', by omega, by omega, by grind, by grind, hI, rfl⟩
  | alphaFirst i =>
    obtain ⟨k', rfl, h1, h2, h3⟩ := h
    cases hma : ma (k' + 1) <;> cases hmb : mb (k' + 1) <;> simp only [ihStep, IHInv]
    exact ⟨k', k' + 1, by omega, by omega, by grind, by grind, h3, rfl⟩
  | done i m =>
    obtain ⟨P, P', hP, hP', h1, h2, h3, h4⟩ := h
    cases hma : ma k <;> cases hmb : mb k <;> simp only [ihStep, IHInv]
    exact ⟨P, P', by omega, by omega, by grind, by grind, h3, h4⟩
  | fail => simp only [ihStep, IHInv]

/-- The state of the automaton for the input head after the cells `0, …, k - 1` describes the
marks on these cells. -/
theorem ihInv_seq (I : ℕ → Option InputSymbol) (ma mb : ℕ → Bool) (k : ℕ) :
    IHInv I ma mb k (ihSeq I ma mb k) := by
  induction k with
  | zero => simp [ihSeq, IHInv]
  | succ k ih => exact ihInv_step I ma mb k _ ih

/-- As long as no cell carries a mark of the input head, the automaton for the input head stays
in its initial state. -/
theorem ihSeq_start (I : ℕ → Option InputSymbol) (ma mb : ℕ → Bool) (k : ℕ)
    (h : ∀ j < k, ma j = false ∧ mb j = false) : ihSeq I ma mb k = .start := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp [ihSeq, ih fun j hj => h j (by omega), h k (by omega), ihStep]

/-- Once the automaton for the input head is in a state `done i m`, it stays there as long as no
further cell carries a mark of the input head. -/
theorem ihSeq_done_of_le (I : ℕ → Option InputSymbol) (ma mb : ℕ → Bool) {k k' : ℕ}
    (hk : k ≤ k') {i : InputSymbol} {m : Move} (hd : ihSeq I ma mb k = .done i m)
    (h : ∀ j, k ≤ j → j < k' → ma j = false ∧ mb j = false) :
    ihSeq I ma mb k' = .done i m := by
  induction k', hk using Nat.le_induction with
  | base => exact hd
  | succ k' hk ih =>
    simp [ihSeq, ih fun j h1 h2 => h j h1 (by omega), h k' hk (by omega), ihStep]

/-- If among the cells `0, …, L - 1` the mark of the source is exactly on the cell `P` and the
mark of the target exactly on the cell `P'`, the cell `P` holds the input symbol `i`, and the
positions `P` and `P'` differ by the move `m`, then the automaton for the input head ends in the
state `done i m`. -/
theorem ihSeq_done (I : ℕ → Option InputSymbol) (ma mb : ℕ → Bool) (L P P' : ℕ)
    (hP : P < L) (hP' : P' < L) (ha : ∀ j < L, ma j = decide (j = P))
    (hb : ∀ j < L, mb j = decide (j = P')) {i : InputSymbol} (hI : I P = some i) {m : Move}
    (hm : Moved m P P') : ihSeq I ma mb L = .done i m := by
  cases m with
  | stay =>
    obtain rfl : P' = P := hm
    refine ihSeq_done_of_le I ma mb (k := P' + 1) (by omega) ?_ (by grind)
    simp [ihSeq, ihSeq_start I ma mb P' (by grind), ha P' hP, hb P' hP, hI, ihStep]
  | left =>
    obtain rfl : P' + 1 = P := hm
    refine ihSeq_done_of_le I ma mb (k := P' + 2) (by omega) ?_ (by grind)
    simp [ihSeq, ihSeq_start I ma mb P' (by grind), ha P' hP', hb P' hP', ha (P' + 1) hP,
      hb (P' + 1) hP, hI, ihStep]
  | right =>
    obtain rfl : P' = P + 1 := hm
    refine ihSeq_done_of_le I ma mb (k := P + 2) (by omega) ?_ (by grind)
    simp [ihSeq, ihSeq_start I ma mb P (by grind), ha P hP, hb P hP, ha (P + 1) hP',
      hb (P + 1) hP', hI, ihStep]

/-- The automaton for the input head ends in the state `done i m` exactly when, among the cells
`0, …, L - 1`, each track carries the mark of the input head on exactly one cell, the cell `P`
of the source holds the input symbol `i`, and the cell `P'` of the target differs from `P` by
the move `m`. -/
theorem ihSeq_eq_done_iff (I : ℕ → Option InputSymbol) (ma mb : ℕ → Bool) (L : ℕ)
    (i : InputSymbol) (m : Move) :
    ihSeq I ma mb L = .done i m ↔
      ∃ P P', P < L ∧ P' < L ∧ (∀ j < L, ma j = decide (j = P)) ∧
        (∀ j < L, mb j = decide (j = P')) ∧ I P = some i ∧ Moved m P P' := by
  constructor
  · intro h
    have := ihInv_seq I ma mb L
    rwa [h] at this
  · rintro ⟨P, P', hP, hP', ha, hb, hI, hm⟩
    exact ihSeq_done I ma mb L P P' hP hP' ha hb hI hm

end Lax238815Proofs.Alternation.SpaceInTime
