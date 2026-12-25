import Lax238815Proofs.Tiling.Semantics.Eval

/-!
# The tiling of a model

A structure in which the sentence of a bounded tiling instance holds, finite or not, gives a
tiling of the grid of side `2 ^ m` with initial condition `c` (`tiling_of_model`); no
hypothesis on the length of `c` is needed. Every cell of the grid is the position of some
element, by induction along the bottom row and then up the columns; one such element is
chosen for every cell, and the tiling gives a cell a colour of its element, the `i`-th
colour of `c` for the `i`-th cell of the bottom row. An element may have several colours:
the constraints hold whatever colours are chosen, since the sentence forbids the wrong
pairs of colours on all pairs of adjacent elements.
-/

namespace Lax238815Proofs.Tiling

open Lax238815.Syntax Lax238815.Semantics Lax238815.BoundedTiling

variable {A : Type} {𝔄 : Struct ℕ ℕ A} {k : ℕ} {T : TilingSystem (Fin k)} {m : ℕ}
  {c : List (Fin k)}

/-- In a grid structure, every cell of the grid of side `2 ^ m` is the position of some
element. -/
theorem IsGrid.exists_cell (h : IsGrid 𝔄 T m c) {i j : ℕ} (hi : i < 2 ^ m) (hj : j < 2 ^ m) :
    ∃ a, column 𝔄 m a = i ∧ row 𝔄 m a = j := by
  have hrow : ∀ i, i < 2 ^ m → ∃ a, column 𝔄 m a = i ∧ row 𝔄 m a = 0 := by
    intro i
    induction i with
    | zero => exact fun _ => h.origin
    | succ i ih =>
      intro hi
      obtain ⟨a, ha, ha'⟩ := ih (by omega)
      obtain ⟨b, hb, hb'⟩ := h.right a
      exact ⟨b, by rw [hb, ha, Nat.mod_eq_of_lt hi], by rw [← hb', ha']⟩
  induction j with
  | zero => exact hrow i hi
  | succ j ih =>
    obtain ⟨a, ha, ha'⟩ := ih (by omega)
    obtain ⟨b, hb, hb'⟩ := h.above a
    exact ⟨b, by rw [← hb', ha], by rw [hb, ha', Nat.mod_eq_of_lt hj]⟩

/-- A grid structure gives a tiling of the grid of side `2 ^ m` with initial condition
`c`. -/
theorem IsGrid.exists_tiling (h : IsGrid 𝔄 T m c) :
    ∃ t : ℕ → ℕ → Fin k, T.Tiles (2 ^ m) t ∧ Initial t c := by
  obtain ⟨a₀, -, -⟩ := h.origin
  -- an element for every cell of the grid
  have hcell : ∀ i j, ∃ a, i < 2 ^ m → j < 2 ^ m → column 𝔄 m a = i ∧ row 𝔄 m a = j := by
    intro i j
    by_cases hij : i < 2 ^ m ∧ j < 2 ^ m
    · obtain ⟨a, ha⟩ := h.exists_cell hij.1 hij.2
      exact ⟨a, fun _ _ => ha⟩
    · exact ⟨a₀, fun hi hj => absurd ⟨hi, hj⟩ hij⟩
  choose e he using hcell
  -- a colour of this element, the one that `c` prescribes where it prescribes one
  have hcol : ∀ i j, ∃ d : Fin k, (i < 2 ^ m → j < 2 ^ m → HasColour 𝔄 d (e i j)) ∧
      (j = 0 → ∀ hi : i < c.length, d = c[i]) := by
    intro i j
    by_cases hc : j = 0 ∧ i < c.length
    · refine ⟨c[i]'hc.2, fun hi hj => ?_, fun _ _ => rfl⟩
      obtain ⟨hx, hy⟩ := he i j hi hj
      exact h.initial i hc.2 (e i j) (by rw [hx, Nat.mod_eq_of_lt hi]) (by rw [hy, hc.1])
    · obtain ⟨d, hd, hd'⟩ := h.coloured (e i j)
      exact ⟨⟨d, hd⟩, fun _ _ => hd', fun hj hi => absurd ⟨hj, hi⟩ hc⟩
  choose t ht ht0 using hcol
  refine ⟨t, ⟨fun i j hi hj => ?_, fun i j hi hj => ?_⟩, fun i hi => ht0 i 0 rfl hi⟩
  · by_contra hH
    have hi' : i < 2 ^ m := by omega
    obtain ⟨hx, hy⟩ := he i j hi' hj
    obtain ⟨hx', hy'⟩ := he (i + 1) j hi hj
    exact h.horizontal _ _ hH (e i j) (e (i + 1) j) (by rw [hx]; omega) (by rw [hx', hx])
      (by rw [hy, hy']) (ht i j hi' hj) (ht (i + 1) j hi hj)
  · by_contra hV
    have hj' : j < 2 ^ m := by omega
    obtain ⟨hx, hy⟩ := he i j hi hj'
    obtain ⟨hx', hy'⟩ := he i (j + 1) hi hj
    exact h.vertical _ _ hV (e i j) (e i (j + 1)) (by rw [hy]; omega) (by rw [hy', hy])
      (by rw [hx, hx']) (ht i j hi hj') (ht i (j + 1) hi hj)

/-- If the sentence of a bounded tiling instance holds in a structure under some
assignment, then the grid of side `2 ^ m` has a tiling with initial condition `c`. The
domain of the structure may be infinite. -/
theorem tiling_of_model {g : Var → A} (h : 𝔄.Sat g (tilingSentence T m c)) :
    ∃ t : ℕ → ℕ → Fin k, T.Tiles (2 ^ m) t ∧ Initial t c :=
  (sat_tilingSentence.1 h).exists_tiling

end Lax238815Proofs.Tiling
