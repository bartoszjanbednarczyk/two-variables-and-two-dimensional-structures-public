import Lax238815Proofs.Tiling.Semantics.Eval

/-!
# The model of a tiling

A tiling of the grid of side `2 ^ m` with initial condition `c`, where `c` is shorter than
`2 ^ m`, gives a finite model of the sentence of the instance (`exists_model_of_tiling`). Its
elements are the cells of the grid, each taken twice, so the model has at least two elements
also for `m = 0`; this is harmless, since the sentence has unary predicates only and no
equality.
-/

namespace Lax238815Proofs.Tiling

open Lax238815.Syntax Lax238815.Semantics Lax238815.BoundedTiling

/-! ### The predicate names are pairwise different -/

/-- The names of the families `tag < 4` are pairwise different: a name determines its family
and its index. -/
theorem name_inj {tag tag' i i' : ℕ} (ht : tag < 4) (ht' : tag' < 4)
    (h : name tag i = name tag' i') : tag = tag' ∧ i = i' := by
  unfold name at h
  have h1 : 0 < 2 ^ i := by positivity
  have h2 : 0 < 2 ^ i' := by positivity
  have h3 : tag = tag' := by omega
  have h4 : 2 ^ i = 2 ^ i' := by omega
  exact ⟨h3, Nat.pow_right_injective (le_refl 2) h4⟩

/-- Different column digits have different predicate names. -/
@[simp] theorem xName_eq_xName {i j : ℕ} : xName i = xName j ↔ i = j :=
  ⟨fun h => (name_inj (by norm_num) (by norm_num) h).2, fun h => h ▸ rfl⟩

/-- Different row digits have different predicate names. -/
@[simp] theorem yName_eq_yName {i j : ℕ} : yName i = yName j ↔ i = j :=
  ⟨fun h => (name_inj (by norm_num) (by norm_num) h).2, fun h => h ▸ rfl⟩

/-- Different colours have different predicate names. -/
@[simp] theorem colName_eq_colName {i j : ℕ} : colName i = colName j ↔ i = j :=
  ⟨fun h => (name_inj (by norm_num) (by norm_num) h).2, fun h => h ▸ rfl⟩

/-- No name of a column predicate is the name of a row predicate. -/
@[simp] theorem xName_ne_yName {i j : ℕ} : xName i ≠ yName j :=
  fun h => absurd (name_inj (by norm_num) (by norm_num) h).1 (by norm_num)

/-- No name of a row predicate is the name of a column predicate. -/
@[simp] theorem yName_ne_xName {i j : ℕ} : yName i ≠ xName j :=
  fun h => absurd (name_inj (by norm_num) (by norm_num) h).1 (by norm_num)

/-- No name of a column predicate is the name of a colour. -/
@[simp] theorem xName_ne_colName {i j : ℕ} : xName i ≠ colName j :=
  fun h => absurd (name_inj (by norm_num) (by norm_num) h).1 (by norm_num)

/-- No name of a colour is the name of a column predicate. -/
@[simp] theorem colName_ne_xName {i j : ℕ} : colName i ≠ xName j :=
  fun h => absurd (name_inj (by norm_num) (by norm_num) h).1 (by norm_num)

/-- No name of a row predicate is the name of a colour. -/
@[simp] theorem yName_ne_colName {i j : ℕ} : yName i ≠ colName j :=
  fun h => absurd (name_inj (by norm_num) (by norm_num) h).1 (by norm_num)

/-- No name of a colour is the name of a row predicate. -/
@[simp] theorem colName_ne_yName {i j : ℕ} : colName i ≠ yName j :=
  fun h => absurd (name_inj (by norm_num) (by norm_num) h).1 (by norm_num)

/-! ### The structure of a colouring of the grid -/

/-- The cells of the grid of side `2 ^ m`, each taken twice: the triple `(i, j, b)` is a copy
of the cell in column `i` and row `j`. -/
abbrev Cell (m : ℕ) : Type := Fin (2 ^ m) × Fin (2 ^ m) × Bool

variable {k : ℕ} (m : ℕ) (t : ℕ → ℕ → Fin k)

/-- The structure of the colouring `t` of the grid of side `2 ^ m`. Its elements are the
cells, each taken twice. The predicates `Xᵢ` and `Yᵢ` hold, at arity one, of a cell if the
`i`-th digit of its column, respectively of its row, is one, and the predicate of a colour
holds of the cells with this colour; no other predicate holds of anything. All constants
are the first copy of the cell in column `0` and row `0`, and the distinguished symbols are
empty relations. -/
def gridStruct : Struct ℕ ℕ (Cell m) where
  rel P l := ∃ a, l = [a] ∧
    ((∃ i, P = xName i ∧ a.1.val.testBit i = true) ∨
      (∃ i, P = yName i ∧ a.2.1.val.testBit i = true) ∨ P = colName (t a.1 a.2.1))
  const _ := (⟨0, by positivity⟩, ⟨0, by positivity⟩, false)
  ord _ _ _ := False

variable {m t}

/-- The predicates of `gridStruct m t` at arity one. -/
theorem gridStruct_rel {P : ℕ} {a : Cell m} :
    (gridStruct m t).rel P [a] ↔
      ((∃ i, P = xName i ∧ a.1.val.testBit i = true) ∨
        (∃ i, P = yName i ∧ a.2.1.val.testBit i = true) ∨ P = colName (t a.1 a.2.1)) := by
  constructor
  · rintro ⟨b, hb, h⟩
    obtain rfl := (List.cons.inj hb).1
    exact h
  · exact fun h => ⟨a, rfl, h⟩

/-- In `gridStruct m t`, the predicate `Xᵢ` holds of a cell if and only if the `i`-th digit
of its column is one. -/
theorem gridStruct_xName {i : ℕ} {a : Cell m} :
    (gridStruct m t).rel (xName i) [a] ↔ a.1.val.testBit i = true := by
  simp [gridStruct_rel]

/-- In `gridStruct m t`, the predicate `Yᵢ` holds of a cell if and only if the `i`-th digit
of its row is one. -/
theorem gridStruct_yName {i : ℕ} {a : Cell m} :
    (gridStruct m t).rel (yName i) [a] ↔ a.2.1.val.testBit i = true := by
  simp [gridStruct_rel]

/-- In `gridStruct m t`, a cell has exactly one colour: the one that `t` gives it. -/
theorem hasColour_gridStruct {j : ℕ} {a : Cell m} :
    HasColour (gridStruct m t) j a ↔ j = t a.1 a.2.1 := by
  simp [HasColour, gridStruct_rel]

/-- In `gridStruct m t`, the column of the cell `(i, j, b)` is `i`. -/
@[simp] theorem column_gridStruct (a : Cell m) : column (gridStruct m t) m a = a.1 :=
  (coord_eq_iff a.1.isLt a).2 fun _ _ => gridStruct_xName

/-- In `gridStruct m t`, the row of the cell `(i, j, b)` is `j`. -/
@[simp] theorem row_gridStruct (a : Cell m) : row (gridStruct m t) m a = a.2.1 :=
  (coord_eq_iff a.2.1.isLt a).2 fun _ _ => gridStruct_yName

/-- The structure of a tiling of the grid of side `2 ^ m` with initial condition `c`, where
`c` is shorter than `2 ^ m`, is a grid structure. -/
theorem isGrid_gridStruct {T : TilingSystem (Fin k)} {c : List (Fin k)}
    (hc : c.length < 2 ^ m) (ht : T.Tiles (2 ^ m) t) (hi : Initial t c) :
    IsGrid (gridStruct m t) T m c where
  origin := ⟨(⟨0, by positivity⟩, ⟨0, by positivity⟩, false), by simp⟩
  right a := ⟨(⟨(a.1 + 1) % 2 ^ m, Nat.mod_lt _ (by positivity)⟩, a.2.1, false), by simp⟩
  above a := ⟨(a.1, ⟨(a.2.1 + 1) % 2 ^ m, Nat.mod_lt _ (by positivity)⟩, false), by simp⟩
  coloured a := ⟨t a.1 a.2.1, (t a.1 a.2.1).isLt, hasColour_gridStruct.2 rfl⟩
  horizontal i j hij a b _ hb hrow ha hb' := by
    rw [column_gridStruct, column_gridStruct] at hb
    rw [row_gridStruct, row_gridStruct] at hrow
    apply hij
    rw [Fin.ext (hasColour_gridStruct.1 ha), Fin.ext (hasColour_gridStruct.1 hb'), hb, ← hrow]
    exact ht.1 a.1 a.2.1 (by have := b.1.isLt; omega) a.2.1.isLt
  vertical i j hij a b _ hb hcol ha hb' := by
    rw [row_gridStruct, row_gridStruct] at hb
    rw [column_gridStruct, column_gridStruct] at hcol
    apply hij
    rw [Fin.ext (hasColour_gridStruct.1 ha), Fin.ext (hasColour_gridStruct.1 hb'), hb, ← hcol]
    exact ht.2 a.1 a.2.1 a.1.isLt (by have := b.2.1.isLt; omega)
  initial i h a hcol hrow := by
    rw [column_gridStruct, Nat.mod_eq_of_lt (h.trans hc)] at hcol
    rw [row_gridStruct] at hrow
    rw [hasColour_gridStruct, hcol, hrow, hi i h]

/-- A tiling of the grid of side `2 ^ m` whose initial condition `c` is shorter than `2 ^ m`
gives a finite model, with at least two elements, of the sentence of the instance. -/
theorem exists_model_of_tiling {T : TilingSystem (Fin k)} {c : List (Fin k)}
    (hc : c.length < 2 ^ m)
    (h : ∃ t : ℕ → ℕ → Fin k, T.Tiles (2 ^ m) t ∧ Initial t c) :
    ∃ (A : Type) (_ : Finite A) (𝔄 : Struct ℕ ℕ A),
      (∃ a b : A, a ≠ b) ∧ 𝔄.Models (tilingSentence T m c) := by
  obtain ⟨t, ht, hi⟩ := h
  refine ⟨Cell m, inferInstance, gridStruct m t, ?_, fun g =>
    sat_tilingSentence.2 (isGrid_gridStruct hc ht hi)⟩
  exact ⟨(⟨0, by positivity⟩, ⟨0, by positivity⟩, false),
    (⟨0, by positivity⟩, ⟨0, by positivity⟩, true), by simp⟩

end Lax238815Proofs.Tiling
