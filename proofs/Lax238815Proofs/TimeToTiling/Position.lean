import Lax238815.DecisionProblems

/-!
# Positions of columns relative to a head

In the tiling that describes a run of a machine, a tile does not say whether a head is on its
column, but where its column lies relative to the head: before it, at it, or after it. The
horizontal constraint `Pos.Adj` allows only the pairs that occur in a row of the form
`before … before here after … after`, so a row cannot show two heads. The vertical constraint
`Pos.Next` says how the position of a column may change when the head moves; it refers to a
proposition `first` that is meant to hold exactly on the leftmost column, where a move to the
left keeps the head in place. The rows of an actual head satisfy both constraints (`adj_pos`;
`next_pos`, if `first` is right about the column of the head when the head moves to the
left). Conversely, the two constraints determine the next row from the current one
(`next_row`), if the head is on a column of the row before and after the move and `first` is
right about the column of the head when the head moves to the left.
-/

namespace Lax238815Proofs.TimeToTiling

open Lax434930.SpaceMachines

/-- Where a column lies relative to a head. -/
inductive Pos
  /-- The column lies before the column of the head. -/
  | before
  /-- The column is the column of the head. -/
  | here
  /-- The column lies after the column of the head. -/
  | after
  deriving DecidableEq

/-- There are three positions. -/
instance : Fintype Pos :=
  ⟨{.before, .here, .after}, fun p => by cases p <;> simp⟩

/-- The position of the column `i` relative to a head on the column `h`. -/
def pos (i h : ℕ) : Pos :=
  if i < h then .before else if i = h then .here else .after

/-- The column `i` lies before a head on the column `h` exactly if `i < h`. -/
theorem pos_eq_before {i h : ℕ} : pos i h = .before ↔ i < h := by
  unfold pos
  split_ifs <;> simp_all

/-- The column `i` is the column of a head on the column `h` exactly if `i = h`. -/
theorem pos_eq_here {i h : ℕ} : pos i h = .here ↔ i = h := by
  unfold pos
  split_ifs <;> simp_all
  omega

/-- The column `i` lies after a head on the column `h` exactly if `h < i`. -/
theorem pos_eq_after {i h : ℕ} : pos i h = .after ↔ h < i := by
  unfold pos
  split_ifs <;> simp_all <;> omega

/-- A head is on its own column. -/
@[simp] theorem pos_self (h : ℕ) : pos h h = .here := pos_eq_here.2 rfl

/-- The pairs of positions of two horizontally adjacent columns: after a column before the
head comes a column that is not after it, and after any other column comes a column after
the head. -/
def Pos.Adj (p p' : Pos) : Prop :=
  (p = .before → p' ≠ .after) ∧ (p ≠ .before → p' = .after)

/-- The pairs of positions of a column before and after a move of the head. The proposition
`first` says that the column is the leftmost one, where a move to the left keeps the head in
place. -/
def Pos.Next (mv : Move) (first : Prop) (p p' : Pos) : Prop :=
  match mv with
  | .stay => p' = p
  | .right => (p ≠ .after → p' = .before) ∧ (p = .after → p' ≠ .before)
  | .left => (p = .after → p' = .after) ∧
      (p = .here → (first → p' = .here) ∧ (¬first → p' = .after)) ∧
      (p = .before → p' ≠ .after)

/-- Adjacent columns of a row with a head have adjacent positions. -/
theorem adj_pos (i h : ℕ) : (pos i h).Adj (pos (i + 1) h) := by
  simp only [Pos.Adj, ne_eq, pos_eq_before, pos_eq_after]
  constructor <;> omega

/-- The positions of a column before and after a move of the head are related by `Next`,
if `first` is right about the column of the head when the head moves to the left. -/
theorem next_pos (mv : Move) (first : Prop) (i h : ℕ)
    (hf : mv = .left → i = h → (first ↔ h = 0)) :
    Pos.Next mv first (pos i h) (pos i (mv.apply h)) := by
  cases mv with
  | stay => rfl
  | right =>
    simp only [Pos.Next, Move.apply, ne_eq, pos_eq_before, pos_eq_after]
    constructor <;> omega
  | left =>
    simp only [Pos.Next, Move.apply, ne_eq, pos_eq_before, pos_eq_after, pos_eq_here]
    refine ⟨by omega, fun hi => ?_, by omega⟩
    have := hf rfl hi
    constructor
    · intro h1
      have := this.1 h1
      omega
    · intro h1
      have : h ≠ 0 := fun h0 => h1 (this.2 h0)
      omega

/-- A row of adjacent positions that shows the head on the column `h` is the row of a head
on the column `h`. -/
theorem eq_pos_of_adj {m h : ℕ} {f : ℕ → Pos}
    (hadj : ∀ i, i + 1 < m → (f i).Adj (f (i + 1))) (hh : h < m) (hf : f h = .here) :
    ∀ i, i < m → f i = pos i h := by
  have hleft : ∀ d i, i + d + 1 = h → f i = .before := by
    intro d
    induction d with
    | zero =>
      intro i hi
      have h1 := hadj i (by omega)
      by_contra hne
      have h2 := h1.2 hne
      rw [show i + 1 = h by omega, hf] at h2
      exact absurd h2 (by decide)
    | succ d ih =>
      intro i hi
      have h1 := hadj i (by omega)
      by_contra hne
      have h2 := h1.2 hne
      rw [ih (i + 1) (by omega)] at h2
      exact absurd h2 (by decide)
  have hright : ∀ d, h + d + 1 < m → f (h + d + 1) = .after := by
    intro d
    induction d with
    | zero =>
      intro hd
      exact (hadj h hd).2 (by rw [hf]; decide)
    | succ d ih =>
      intro hd
      exact (hadj (h + d + 1) hd).2 (by rw [ih (by omega)]; decide)
  intro i hi
  rcases Nat.lt_trichotomy i h with h1 | h1 | h1
  · rw [hleft (h - i - 1) i (by omega), eq_comm, pos_eq_before]
    exact h1
  · rw [h1, hf, pos_self]
  · have := hright (i - h - 1) (by omega)
    rw [show h + (i - h - 1) + 1 = i by omega] at this
    rw [this, eq_comm, pos_eq_after]
    exact h1

/-- A row of adjacent positions, each related by `Next` to the position of its column in the
row of a head on the column `h`, is the row of the moved head, if the head is on a column of
the row before and after the move (`h < m` and `mv.apply h < m`) and `first` is right about
the column of the head when the head moves to the left. -/
theorem next_row {m h : ℕ} {mv : Move} {first : ℕ → Prop} {f : ℕ → Pos}
    (hadj : ∀ i, i + 1 < m → (f i).Adj (f (i + 1)))
    (hnext : ∀ i, i < m → Pos.Next mv (first i) (pos i h) (f i))
    (hh : h < m) (hh' : mv.apply h < m) (hfirst : mv = .left → (first h ↔ h = 0)) :
    ∀ i, i < m → f i = pos i (mv.apply h) := by
  refine eq_pos_of_adj hadj hh' ?_
  cases mv with
  | stay =>
    have := hnext h hh
    simpa [Pos.Next, Move.apply] using this
  | right =>
    have h1 := hnext h hh
    have h2 := hnext (h + 1) hh'
    have h3 := hadj h hh'
    simp only [Pos.Next, pos_self, ne_eq] at h1 h2
    have h4 : f h = .before := h1.1 (by decide)
    have h5 : f (h + 1) ≠ .before := h2.2 (pos_eq_after.2 (by omega))
    have h6 : f (h + 1) ≠ .after := h3.1 h4
    change f (h + 1) = .here
    cases hc : f (h + 1) <;> simp_all
  | left =>
    change f (h - 1) = .here
    rcases Nat.eq_zero_or_pos h with h0 | h0
    · subst h0
      have h1 := hnext 0 hh
      simp only [Pos.Next, pos_self] at h1
      exact (h1.2.1 trivial).1 ((hfirst rfl).2 rfl)
    · have h1 := hnext h hh
      have h2 := hnext (h - 1) (by omega)
      have h3 := hadj (h - 1) (by omega)
      simp only [Pos.Next, pos_self] at h1 h2
      have h4 : f h = .after := (h1.2.1 trivial).2 (fun hf => by have := (hfirst rfl).1 hf; omega)
      have h5 : f (h - 1) ≠ .after := h2.2.2 (pos_eq_before.2 (by omega))
      rw [show h - 1 + 1 = h by omega] at h3
      have h6 : f (h - 1) ≠ .before := fun hb => h3.1 hb h4
      cases hc : f (h - 1) <;> simp_all

end Lax238815Proofs.TimeToTiling
