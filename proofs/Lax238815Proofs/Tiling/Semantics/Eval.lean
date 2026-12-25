import Lax238815Proofs.Tiling.Semantics.Bits
import Lax238815Proofs.Tiling.Semantics.Wellformed
import Lax238815.Semantics

/-!
# Satisfaction of the sentence of a bounded tiling instance

Every element of a structure has a column and a row: the numbers below `2 ^ m` whose binary
digits are given by the predicates `X₀, …, X_{m-1}` and `Y₀, …, Y_{m-1}`. This file
translates the satisfaction of the pieces of the sentence into statements about columns,
rows and colours, and shows that the sentence holds if and only if the structure is a
grid structure (`IsGrid`): the seven conditions that the conjuncts of the sentence express.
-/

namespace Lax238815Proofs.Tiling

open Lax238815.Syntax Lax238815.Semantics Lax238815.BoundedTiling

variable {A : Type} (𝔄 : Struct ℕ ℕ A)

/-! ### Connectives -/

section Connectives

variable {𝔄} {g : Var → A} {φ ψ : Formula ℕ ℕ}

/-- A conjunction of a list holds if and only if all its members hold. -/
theorem sat_bigAnd {l : List (Formula ℕ ℕ)} :
    𝔄.Sat g (Formula.bigAnd l) ↔ ∀ φ ∈ l, 𝔄.Sat g φ := by
  induction l with
  | nil => simp [Formula.bigAnd, Struct.Sat]
  | cons φ l ih => simp [Formula.bigAnd, Struct.Sat, ih]

/-- A disjunction of a list holds if and only if one of its members holds. -/
theorem sat_bigOr {l : List (Formula ℕ ℕ)} :
    𝔄.Sat g (Formula.bigOr l) ↔ ∃ φ ∈ l, 𝔄.Sat g φ := by
  induction l with
  | nil => simp [Formula.bigOr, Struct.Sat]
  | cons φ l ih => simp [Formula.bigOr, Struct.Sat, ih]

/-- The conjunction of `f 0, …, f (m - 1)` holds if and only if all `f i` with `i < m` hold. -/
theorem sat_bigAnd_range {f : ℕ → Formula ℕ ℕ} {m : ℕ} :
    𝔄.Sat g (Formula.bigAnd ((List.range m).map f)) ↔ ∀ i < m, 𝔄.Sat g (f i) := by
  simp [sat_bigAnd]

/-- The disjunction of `f 0, …, f (m - 1)` holds if and only if some `f i` with `i < m` holds. -/
theorem sat_bigOr_range {f : ℕ → Formula ℕ ℕ} {m : ℕ} :
    𝔄.Sat g (Formula.bigOr ((List.range m).map f)) ↔ ∃ i < m, 𝔄.Sat g (f i) := by
  simp [sat_bigOr]

/-- A negation holds if and only if the negated formula does not hold. -/
theorem sat_neg : 𝔄.Sat g (.neg φ) ↔ ¬ 𝔄.Sat g φ := Iff.rfl

/-- A conjunction holds if and only if both conjuncts hold. -/
theorem sat_and : 𝔄.Sat g (.and φ ψ) ↔ 𝔄.Sat g φ ∧ 𝔄.Sat g ψ := Iff.rfl

/-- An implication holds if and only if its conclusion holds whenever its premise does. -/
theorem sat_imp : 𝔄.Sat g (Formula.imp φ ψ) ↔ (𝔄.Sat g φ → 𝔄.Sat g ψ) := by
  simp only [Formula.imp, Struct.Sat]
  tauto

/-- An equivalence holds if and only if both sides hold or both do not. -/
theorem sat_iff : 𝔄.Sat g (Formula.iff φ ψ) ↔ (𝔄.Sat g φ ↔ 𝔄.Sat g ψ) := by
  simp only [Formula.iff, Struct.Sat, sat_imp]
  tauto

/-- `∃v φ` holds if and only if `φ` holds for some value of `v`. -/
theorem sat_ex {v : Var} : 𝔄.Sat g (.ex v φ) ↔ ∃ a, 𝔄.Sat (Function.update g v a) φ :=
  Iff.rfl

/-- `∀v φ` holds if and only if `φ` holds for every value of `v`. -/
theorem sat_all {v : Var} : 𝔄.Sat g (.all v φ) ↔ ∀ a, 𝔄.Sat (Function.update g v a) φ :=
  Iff.rfl

/-- After `x` is set to `a`, the value of `x` is `a`. -/
theorem update_x_x (a : A) : Function.update g .x a .x = a := by simp

/-- After `y` is set to `a`, the value of `y` is `a`. -/
theorem update_y_y (a : A) : Function.update g .y a .y = a := by simp

/-- Setting `y` does not change the value of `x`. -/
theorem update_y_x (a : A) : Function.update g .y a .x = g .x := by simp

end Connectives

/-! ### Coordinates -/

/-- The coordinate of the element `a` with the names `N`: the number below `2 ^ m` whose
`i`-th binary digit is one if and only if the predicate `N i` holds of `a`. -/
noncomputable def coord (N : ℕ → ℕ) (m : ℕ) (a : A) : ℕ := num (fun i => 𝔄.rel (N i) [a]) m

/-- The column of an element: its coordinate with the names `X₀, …, X_{m-1}`. -/
noncomputable def column (m : ℕ) (a : A) : ℕ := coord 𝔄 xName m a

/-- The row of an element: its coordinate with the names `Y₀, …, Y_{m-1}`. -/
noncomputable def row (m : ℕ) (a : A) : ℕ := coord 𝔄 yName m a

/-- The element `a` has the colour `j`: the predicate of this colour holds of it. An element
may have several colours. -/
def HasColour (j : ℕ) (a : A) : Prop := 𝔄.rel (colName j) [a]

variable {𝔄} {g : Var → A} {N : ℕ → ℕ} {m : ℕ}

/-- A coordinate is below `2 ^ m`. -/
theorem coord_lt (N : ℕ → ℕ) (m : ℕ) (a : A) : coord 𝔄 N m a < 2 ^ m := num_lt _ _

/-- For `i < m`, the `i`-th digit of the coordinate of `a` is one if and only if the predicate
`N i` holds of `a`. -/
theorem testBit_coord {i : ℕ} (hi : i < m) (a : A) :
    (coord 𝔄 N m a).testBit i = true ↔ 𝔄.rel (N i) [a] := by
  rw [coord, testBit_num]
  exact ⟨fun h => h.2, fun h => ⟨hi, h⟩⟩

/-- The coordinate of `a` is the number `u` below `2 ^ m` if and only if the predicates
describe the digits of `u`. -/
theorem coord_eq_iff {u : ℕ} (hu : u < 2 ^ m) (a : A) :
    coord 𝔄 N m a = u ↔ ∀ i < m, (𝔄.rel (N i) [a] ↔ u.testBit i = true) :=
  num_eq_iff hu

/-- `digit N i v` says that the predicate `N i` holds of `v`. -/
theorem sat_digit {i : ℕ} {v : Var} : 𝔄.Sat g (digit N i v) ↔ 𝔄.rel (N i) [g v] := Iff.rfl

/-- `col j v` says that `v` has the colour `j`. -/
theorem sat_col {j : ℕ} {v : Var} : 𝔄.Sat g (col j v) ↔ HasColour 𝔄 j (g v) := Iff.rfl

/-- `ones N i v` says that the predicates `N j` with `j < i` all hold of `v`: the `i` lowest
digits of its coordinate are one. -/
theorem sat_ones_iff_forall {i : ℕ} {v : Var} :
    𝔄.Sat g (ones N i v) ↔ ∀ j < i, 𝔄.rel (N j) [g v] :=
  sat_bigAnd_range

/-- `ones N m v` says that the coordinate of `v` is `2 ^ m - 1`. -/
theorem sat_ones {v : Var} : 𝔄.Sat g (ones N m v) ↔ coord 𝔄 N m (g v) = 2 ^ m - 1 := by
  rw [sat_ones_iff_forall, ← all_ones_iff (coord_lt N m _)]
  exact forall₂_congr fun i hi => (testBit_coord hi _).symm

/-- `zero N m v` says that the coordinate of `v` is `0`. -/
theorem sat_zero {v : Var} : 𝔄.Sat g (zero N m v) ↔ coord 𝔄 N m (g v) = 0 := by
  rw [zero, sat_bigAnd_range, ← all_zeros_iff (coord_lt N m _)]
  exact forall₂_congr fun i hi => not_congr (testBit_coord hi _).symm

/-- `equals N m i v` says that the coordinate of `v` is the remainder of `i` modulo
`2 ^ m`. -/
theorem sat_equals {i : ℕ} {v : Var} :
    𝔄.Sat g (equals N m i v) ↔ coord 𝔄 N m (g v) = i % 2 ^ m := by
  rw [equals, sat_bigAnd_range, coord_eq_iff (Nat.mod_lt _ (by positivity))]
  refine forall₂_congr fun b hb => ?_
  have hmod : (i % 2 ^ m).testBit b = i.testBit b := by simp [Nat.testBit_mod_two_pow, hb]
  rw [hmod]
  by_cases h : i.testBit b = true
  · simp only [h, if_true, iff_true]
    exact sat_digit
  · simp only [h, if_false, iff_false, Bool.false_eq_true]
    exact not_congr sat_digit

/-- `same N m` says that `x` and `y` have the same coordinate. -/
theorem sat_same : 𝔄.Sat g (same N m) ↔ coord 𝔄 N m (g .x) = coord 𝔄 N m (g .y) := by
  rw [same, sat_bigAnd_range, coord, coord, num_eq_num_iff]
  exact forall₂_congr fun i _ => sat_iff

/-- `next N m` says that the coordinate of `y` is that of `x` plus one, modulo `2 ^ m`. -/
theorem sat_next :
    𝔄.Sat g (next N m) ↔ coord 𝔄 N m (g .y) = (coord 𝔄 N m (g .x) + 1) % 2 ^ m := by
  rw [next, sat_bigAnd_range, ← next_iff (coord_lt N m _)]
  refine forall₂_congr fun i hi => ?_
  rw [sat_iff, sat_iff, sat_ones_iff_forall, testBit_coord hi, testBit_coord hi]
  exact iff_congr Iff.rfl
    (forall₂_congr fun j hj => (testBit_coord (hj.trans hi) _).symm)

/-- `right m` says that the column of `y` is that of `x` plus one, modulo `2 ^ m`, and that
`x` and `y` are in the same row. -/
theorem sat_right : 𝔄.Sat g (right m) ↔
    column 𝔄 m (g .y) = (column 𝔄 m (g .x) + 1) % 2 ^ m ∧ row 𝔄 m (g .x) = row 𝔄 m (g .y) :=
  and_congr sat_next sat_same

/-- `above m` says that the row of `y` is that of `x` plus one, modulo `2 ^ m`, and that `x`
and `y` are in the same column. -/
theorem sat_above : 𝔄.Sat g (above m) ↔
    row 𝔄 m (g .y) = (row 𝔄 m (g .x) + 1) % 2 ^ m ∧ column 𝔄 m (g .x) = column 𝔄 m (g .y) :=
  and_congr sat_next sat_same

/-! ### The conjuncts -/

/-- `origin m` says that some element is in column `0` and row `0`. -/
theorem sat_origin : 𝔄.Sat g (origin m) ↔ ∃ a, column 𝔄 m a = 0 ∧ row 𝔄 m a = 0 := by
  simp only [origin, sat_ex, sat_and, sat_zero, update_x_x, column, row]

/-- `hasRight m` says that every element has an element in the same row and in the next
column, modulo `2 ^ m`. -/
theorem sat_hasRight : 𝔄.Sat g (hasRight m) ↔
    ∀ a, ∃ b, column 𝔄 m b = (column 𝔄 m a + 1) % 2 ^ m ∧ row 𝔄 m a = row 𝔄 m b := by
  simp only [hasRight, sat_ex, sat_all, sat_right, update_y_y, update_y_x, update_x_x]

/-- `hasAbove m` says that every element has an element in the same column and in the next
row, modulo `2 ^ m`. -/
theorem sat_hasAbove : 𝔄.Sat g (hasAbove m) ↔
    ∀ a, ∃ b, row 𝔄 m b = (row 𝔄 m a + 1) % 2 ^ m ∧ column 𝔄 m a = column 𝔄 m b := by
  simp only [hasAbove, sat_ex, sat_all, sat_above, update_y_y, update_y_x, update_x_x]

/-- `coloured k` says that every element has one of the colours below `k`, possibly several. -/
theorem sat_coloured {k : ℕ} : 𝔄.Sat g (coloured k) ↔ ∀ a, ∃ j < k, HasColour 𝔄 j a := by
  simp only [coloured, sat_all, sat_bigOr_range, sat_col, update_x_x]

/-- `noRight m i j` says that no element outside the last column with the colour `i` has an
element with the colour `j` in the same row and in the next column. -/
theorem sat_noRight {i j : ℕ} : 𝔄.Sat g (noRight m i j) ↔
    ∀ a b, column 𝔄 m a ≠ 2 ^ m - 1 → column 𝔄 m b = column 𝔄 m a + 1 →
      row 𝔄 m a = row 𝔄 m b → HasColour 𝔄 i a → ¬ HasColour 𝔄 j b := by
  simp only [noRight, sat_all, sat_imp, sat_and, sat_neg, sat_ones, sat_right, sat_col,
    update_y_y, update_y_x, update_x_x, column, and_imp]
  refine forall₂_congr fun a b => forall_congr' fun h => ?_
  have hlt := coord_lt xName m a (𝔄 := 𝔄)
  rw [Nat.mod_eq_of_lt (by omega)]

/-- `noAbove m i j` says that no element outside the last row with the colour `i` has an
element with the colour `j` in the same column and in the next row. -/
theorem sat_noAbove {i j : ℕ} : 𝔄.Sat g (noAbove m i j) ↔
    ∀ a b, row 𝔄 m a ≠ 2 ^ m - 1 → row 𝔄 m b = row 𝔄 m a + 1 →
      column 𝔄 m a = column 𝔄 m b → HasColour 𝔄 i a → ¬ HasColour 𝔄 j b := by
  simp only [noAbove, sat_all, sat_imp, sat_and, sat_neg, sat_ones, sat_above, sat_col,
    update_y_y, update_y_x, update_x_x, row, and_imp]
  refine forall₂_congr fun a b => forall_congr' fun h => ?_
  have hlt := coord_lt yName m a (𝔄 := 𝔄)
  rw [Nat.mod_eq_of_lt (by omega)]

/-- `initial m i j` says that every element in row `0` and in column `i` modulo `2 ^ m` has
the colour `j`. -/
theorem sat_initial {i j : ℕ} : 𝔄.Sat g (initial m i j) ↔
    ∀ a, column 𝔄 m a = i % 2 ^ m → row 𝔄 m a = 0 → HasColour 𝔄 j a := by
  simp only [initial, sat_all, sat_imp, sat_and, sat_equals, sat_zero, sat_col, update_x_x,
    column, row, and_imp]

/-! ### Grid structures -/

/-- A pair of colours is in the list `forbidden R` if and only if `R` does not relate it. -/
theorem mem_forbidden {k : ℕ} {R : Fin k → Fin k → Prop} {p : Fin k × Fin k} :
    p ∈ forbidden R ↔ ¬ R p.1 p.2 := by
  obtain ⟨a, b⟩ := p
  simp [forbidden]

variable (𝔄) in
/-- A grid structure for the tiling system `T`, the grid of side `2 ^ m` and the word `c`:
the seven conditions that the conjuncts of the sentence of the instance express, one for
every kind of conjunct. -/
structure IsGrid {k : ℕ} (T : TilingSystem (Fin k)) (m : ℕ) (c : List (Fin k)) : Prop where
  /-- There is an element in column `0` and row `0`. -/
  origin : ∃ a, column 𝔄 m a = 0 ∧ row 𝔄 m a = 0
  /-- Every element has an element in the same row and in the next column, modulo `2 ^ m`. -/
  right : ∀ a, ∃ b, column 𝔄 m b = (column 𝔄 m a + 1) % 2 ^ m ∧ row 𝔄 m a = row 𝔄 m b
  /-- Every element has an element in the same column and in the next row, modulo `2 ^ m`. -/
  above : ∀ a, ∃ b, row 𝔄 m b = (row 𝔄 m a + 1) % 2 ^ m ∧ column 𝔄 m a = column 𝔄 m b
  /-- Every element has at least one of the colours below `k`. -/
  coloured : ∀ a, ∃ j < k, HasColour 𝔄 j a
  /-- If `T.H` does not allow `j` to the right of `i`, then no element with the colour `i`
  has an element with the colour `j` in the same row and in the next column. The hypothesis
  that `a` is not in the last column follows from the one on the column of `b`; it is kept
  because the conjunct `noRight` has it. -/
  horizontal : ∀ i j : Fin k, ¬ T.H i j → ∀ a b, column 𝔄 m a ≠ 2 ^ m - 1 →
    column 𝔄 m b = column 𝔄 m a + 1 → row 𝔄 m a = row 𝔄 m b →
    HasColour 𝔄 i a → ¬ HasColour 𝔄 j b
  /-- If `T.V` does not allow `j` above `i`, then no element with the colour `i` has an
  element with the colour `j` in the same column and in the next row. The hypothesis that
  `a` is not in the last row follows from the one on the row of `b`; it is kept because the
  conjunct `noAbove` has it. -/
  vertical : ∀ i j : Fin k, ¬ T.V i j → ∀ a b, row 𝔄 m a ≠ 2 ^ m - 1 →
    row 𝔄 m b = row 𝔄 m a + 1 → column 𝔄 m a = column 𝔄 m b →
    HasColour 𝔄 i a → ¬ HasColour 𝔄 j b
  /-- For `i < |c|`, the elements in row `0` and in column `i` modulo `2 ^ m` have the
  `i`-th colour of `c`. -/
  initial : ∀ (i : ℕ) (h : i < c.length) (a : A), column 𝔄 m a = i % 2 ^ m → row 𝔄 m a = 0 →
    HasColour 𝔄 c[i] a

/-- The sentence of a bounded tiling instance holds in a structure, under any assignment, if
and only if the structure is a grid structure. -/
theorem sat_tilingSentence {k : ℕ} {T : TilingSystem (Fin k)} {c : List (Fin k)} :
    𝔄.Sat g (tilingSentence T m c) ↔ IsGrid 𝔄 T m c := by
  rw [tilingSentence, sat_bigAnd]
  constructor
  · intro h
    have h' := fun φ hφ => h φ (mem_conjuncts.2 hφ)
    refine ⟨sat_origin.1 (h' _ (Or.inl rfl)), sat_hasRight.1 (h' _ (Or.inr (Or.inl rfl))),
      sat_hasAbove.1 (h' _ (Or.inr (Or.inr (Or.inl rfl)))),
      sat_coloured.1 (h' _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))), ?_, ?_, ?_⟩
    · intro i j hij
      exact sat_noRight.1 (h' _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨(i, j), mem_forbidden.2 hij, rfl⟩))))))
    · intro i j hij
      exact sat_noAbove.1 (h' _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨(i, j), mem_forbidden.2 hij, rfl⟩)))))))
    · intro i hi
      exact sat_initial.1 (h' _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨(c[i], i), List.mem_zipIdx_iff_getElem?.2 (by simp [hi]), rfl⟩)))))))
  · intro h φ hφ
    rcases mem_conjuncts.1 hφ with rfl | rfl | rfl | rfl | ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩ |
      ⟨p, hp, rfl⟩
    · exact sat_origin.2 h.origin
    · exact sat_hasRight.2 h.right
    · exact sat_hasAbove.2 h.above
    · exact sat_coloured.2 h.coloured
    · exact sat_noRight.2 (h.horizontal p.1 p.2 (mem_forbidden.1 hp))
    · exact sat_noAbove.2 (h.vertical p.1 p.2 (mem_forbidden.1 hp))
    · obtain ⟨hi, hc⟩ := List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 hp)
      rw [← hc]
      exact sat_initial.2 (h.initial p.2 hi)

end Lax238815Proofs.Tiling
