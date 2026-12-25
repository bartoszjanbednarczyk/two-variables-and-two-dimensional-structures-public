import Lax238815.BoundedTiling
import Lax238815.Syntax

/-!
# The sentence of a bounded tiling instance

For a tiling system with the colours `0, …, k - 1`, a number `m` and a word `c` of colours,
this file defines a sentence of the two-variable fragment, with unary predicates only and
without equality, that describes the tilings of the square grid of side `2 ^ m` with initial
condition `c`. An element of a model stands for a cell of the grid: the predicates
`X₀, …, X_{m-1}` give the binary digits of its column, `Y₀, …, Y_{m-1}` those of its row, and
the predicates of the colours give its colours, of which it has at least one.

This is the sentence `φ_c` in the proof of Lemma 3.17 of Pratt-Hartmann's *Fragments of
First-Order Logic* (2023), with the following differences. The grid has side `2 ^ m` for any
`m`, not only for the length of `c`. The constraints `noRight` and `noAbove`, the book's
(3.15) and (3.16), apply only to cells outside the last column, respectively the last row;
in exchange `hasRight` and `hasAbove`, the book's (3.13) and (3.14), apply to all cells,
where the cell after the last one is the first. No conjunct says that a cell has at most one
colour. The initial condition is read along the bottom row.

The names of the predicates are chosen so that their binary digits are easy to write: the
`i`-th name of a family has the two digits of the family, a one, and `i` further ones. The
name `0` is not used.
-/

namespace Lax238815Proofs.Tiling

open Lax238815.Syntax Lax238815.BoundedTiling

/-- The `i`-th predicate name of the family `tag`, for `tag < 4`. Its binary digits, the
least significant one first, are the two digits of `tag`, a one, and `i` further ones. -/
def name (tag i : ℕ) : ℕ := 8 * (2 ^ i - 1) + 4 + tag

/-- The name of the predicate for the `i`-th binary digit of the column. -/
def xName (i : ℕ) : ℕ := name 0 i

/-- The name of the predicate for the `i`-th binary digit of the row. -/
def yName (i : ℕ) : ℕ := name 1 i

/-- The name of the predicate of the colour `j`. -/
def colName (j : ℕ) : ℕ := name 2 j

/-- The atom `P(v)` for the unary predicate named `P`. -/
def unary (P : ℕ) (v : Var) : Formula ℕ ℕ := Formula.rel P [Term.var v]

/-- The `i`-th digit of the coordinate with the names `N` is one at `v`. -/
def digit (N : ℕ → ℕ) (i : ℕ) (v : Var) : Formula ℕ ℕ := unary (N i) v

/-- The cell `v` has the colour `j`. -/
def col (j : ℕ) (v : Var) : Formula ℕ ℕ := unary (colName j) v

/-- The coordinate of `v` is `0`: all its `m` digits are zero. -/
def zero (N : ℕ → ℕ) (m : ℕ) (v : Var) : Formula ℕ ℕ :=
  Formula.bigAnd ((List.range m).map fun i => .neg (digit N i v))

/-- The coordinate of `v` is `2 ^ m - 1`: all its `m` digits are one. -/
def ones (N : ℕ → ℕ) (m : ℕ) (v : Var) : Formula ℕ ℕ :=
  Formula.bigAnd ((List.range m).map fun i => digit N i v)

/-- The coordinate of `v` is the number `i`, read modulo `2 ^ m`. -/
def equals (N : ℕ → ℕ) (m i : ℕ) (v : Var) : Formula ℕ ℕ :=
  Formula.bigAnd ((List.range m).map fun b =>
    if i.testBit b then digit N b v else .neg (digit N b v))

/-- The cells `x` and `y` have the same coordinate. -/
def same (N : ℕ → ℕ) (m : ℕ) : Formula ℕ ℕ :=
  Formula.bigAnd ((List.range m).map fun i => Formula.iff (digit N i .x) (digit N i .y))

/-- The coordinate of `y` is that of `x` plus one, modulo `2 ^ m`: the `i`-th digit changes
if and only if all lower digits of `x` are one. -/
def next (N : ℕ → ℕ) (m : ℕ) : Formula ℕ ℕ :=
  Formula.bigAnd ((List.range m).map fun i =>
    Formula.iff (Formula.iff (digit N i .y) (.neg (digit N i .x))) (ones N i .x))

/-- `y` is the cell to the right of `x`, where the column after the last one is the first. -/
def right (m : ℕ) : Formula ℕ ℕ := .and (next xName m) (same yName m)

/-- `y` is the cell above `x`, where the row after the last one is the first. -/
def above (m : ℕ) : Formula ℕ ℕ := .and (next yName m) (same xName m)

/-- There is a cell in column `0` and row `0`. -/
def origin (m : ℕ) : Formula ℕ ℕ := .ex .x (.and (zero xName m .x) (zero yName m .x))

/-- Every cell has a cell to its right. -/
def hasRight (m : ℕ) : Formula ℕ ℕ := .all .x (.ex .y (right m))

/-- Every cell has a cell above it. -/
def hasAbove (m : ℕ) : Formula ℕ ℕ := .all .x (.ex .y (above m))

/-- Every cell has at least one of the colours `0, …, k - 1`. -/
def coloured (k : ℕ) : Formula ℕ ℕ :=
  .all .x (Formula.bigOr ((List.range k).map fun j => col j .x))

/-- A cell that is not in the last column and the cell to its right do not have the colours
`a` and `b`. -/
def noRight (m a b : ℕ) : Formula ℕ ℕ :=
  .all .x (.all .y (Formula.imp
    (.and (.and (.neg (ones xName m .x)) (right m)) (col a .x)) (.neg (col b .y))))

/-- A cell that is not in the last row and the cell above it do not have the colours `a`
and `b`. -/
def noAbove (m a b : ℕ) : Formula ℕ ℕ :=
  .all .x (.all .y (Formula.imp
    (.and (.and (.neg (ones yName m .x)) (above m)) (col a .x)) (.neg (col b .y))))

/-- The cell in column `i`, read modulo `2 ^ m`, and row `0` has the colour `a`. -/
def initial (m i a : ℕ) : Formula ℕ ℕ :=
  .all .x (Formula.imp (.and (equals xName m i .x) (zero yName m .x)) (col a .x))

open Classical in
/-- The pairs of colours that the relation `R` forbids. -/
noncomputable def forbidden {k : ℕ} (R : Fin k → Fin k → Prop) : List (Fin k × Fin k) :=
  (List.finRange k ×ˢ List.finRange k).filter fun p => decide (¬ R p.1 p.2)

/-- The conjuncts of the sentence of the instance `c` for the grid of side `2 ^ m`. -/
noncomputable def conjuncts {k : ℕ} (T : TilingSystem (Fin k)) (m : ℕ) (c : List (Fin k)) :
    List (Formula ℕ ℕ) :=
  [origin m, hasRight m, hasAbove m, coloured k] ++
    (forbidden T.H).map (fun p => noRight m p.1 p.2) ++
    (forbidden T.V).map (fun p => noAbove m p.1 p.2) ++
    c.zipIdx.map (fun p => initial m p.2 p.1)

/-- The sentence of the instance `c` for the grid of side `2 ^ m`: its finite models
describe the tilings of this grid with initial condition `c`. -/
noncomputable def tilingSentence {k : ℕ} (T : TilingSystem (Fin k)) (m : ℕ)
    (c : List (Fin k)) : Formula ℕ ℕ :=
  Formula.bigAnd (conjuncts T m c)

end Lax238815Proofs.Tiling
