import Lax238815Proofs.Alternation.SpaceInTime.Program

/-!
# Marks of the layout routine on regions

The head of a loop of the layout routine marks the first cell of the region that is eligible
for the loop, and the end of the loop clears the marks of the loop. This file describes both
operations on lists of cells: the region after the head sweep (`markFirst`), how the number of
eligible cells, the number of input cells and the marks of the other loops behave, and the
regions whose marks of the lowest loops are all clear (`CleanTo`).
-/

namespace Lax238815Proofs.Alternation.SpaceInTime

open Lax434930.SpaceMachines Lax434930.PolynomialTime

variable {p : Params}

/-! ### Marks of single cells -/

/-- Setting a mark does not change the input track of a cell. -/
@[simp] theorem setMark_inp (c : Cell p) (j : Fin (p.deg + 1)) (v : Bool) :
    (setMark c j v).inp = c.inp := rfl

/-- After the mark of the loop `j` is set to `v`, it is `v`. -/
@[simp] theorem setMark_mark_self (c : Cell p) (j : Fin (p.deg + 1)) (v : Bool) :
    (setMark c j v).mark j = v := by
  simp [setMark]

/-- Setting the mark of the loop `j` does not change the mark of another loop `i`. -/
theorem setMark_mark_of_ne (c : Cell p) {i j : Fin (p.deg + 1)} (h : i ≠ j) (v : Bool) :
    (setMark c j v).mark i = c.mark i := by
  simp [setMark, h]

/-- Setting the same mark twice is setting it to the second value. -/
@[simp] theorem setMark_setMark (c : Cell p) (j : Fin (p.deg + 1)) (v v' : Bool) :
    setMark (setMark c j v) j v' = setMark c j v' := by
  simp [setMark]

/-- Clearing a mark that is clear does not change the cell. -/
theorem setMark_false_eq_self (c : Cell p) (j : Fin (p.deg + 1)) (h : c.mark j = false) :
    setMark c j false = c := by
  cases c
  simp only [setMark] at h ⊢
  rw [← h, Function.update_eq_self]

/-- A cell with the mark of the loop `j` is not eligible for the loop `j`. -/
@[simp] theorem eligible_setMark_true (c : Cell p) (j : Fin (p.deg + 1)) :
    eligible j (setMark c j true) = false := by
  simp [eligible]

/-- A cell beyond the input carries no mark. -/
@[simp] theorem pad_mark (i : Fin (p.deg + 1)) : (Cell.pad p).mark i = false := rfl

/-- A cell beyond the input has an empty input track. -/
@[simp] theorem pad_inp : (Cell.pad p).inp = none := rfl

/-- Clearing a mark of a cell beyond the input does not change it. -/
@[simp] theorem setMark_pad (j : Fin (p.deg + 1)) : setMark (Cell.pad p) j false = Cell.pad p :=
  setMark_false_eq_self _ _ rfl

/-- A cell beyond the input is not eligible for a loop other than the doubling loop. -/
theorem eligible_pad (j : Fin (p.deg + 1)) (hj : j.val ≠ 0) :
    eligible j (Cell.pad p) = false := by
  simp [eligible, hj]

/-- The marked cell that the doubling loop adds is not eligible for the doubling loop. -/
theorem eligible_padMarked (j : Fin (p.deg + 1)) (hj : j.val = 0) :
    eligible j (Cell.padMarked p) = false := by
  have : j = 0 := Fin.ext (by simpa using hj)
  simp [eligible, Cell.padMarked, this]

/-- Clearing the mark of the doubling loop turns the cell that the loop adds into a cell beyond
the input without marks. -/
theorem setMark_padMarked (j : Fin (p.deg + 1)) (hj : j.val = 0) :
    setMark (Cell.padMarked p) j false = Cell.pad p := by
  have hj0 : j = 0 := Fin.ext (by simpa using hj)
  subst hj0
  simp only [setMark, Cell.padMarked, Cell.pad, Cell.base, Cell.mk.injEq, true_and]
  funext i
  by_cases hi : i = 0 <;> simp [Function.update, hi]

/-! ### The head sweep of a loop -/

/-- The region after the head sweep of the loop `j`: the first eligible cell is marked. -/
def markFirst (j : Fin (p.deg + 1)) : List (Cell p) → List (Cell p)
  | [] => []
  | c :: x => if eligible j c then setMark c j true :: x else c :: markFirst j x

/-- Once a cell has been marked, the head sweep changes nothing more. -/
theorem mealyRun_headStep_true (j : Fin (p.deg + 1)) (x : List (Cell p)) :
    Transducer.mealyRun (headStep j) true x = (true, x) := by
  induction x with
  | nil => rfl
  | cons c x ih => simp [Transducer.mealyRun, headStep, ih]

/-- The head sweep of the loop `j` marks the first eligible cell and ends in the state that
tells whether the region had an eligible cell. -/
theorem mealyRun_headStep_false (j : Fin (p.deg + 1)) (x : List (Cell p)) :
    Transducer.mealyRun (headStep j) false x = (x.any (eligible j), markFirst j x) := by
  induction x with
  | nil => rfl
  | cons c x ih =>
    by_cases h : eligible j c
    · simp [Transducer.mealyRun, headStep, h, markFirst, mealyRun_headStep_true]
    · simp [Transducer.mealyRun, headStep, h, markFirst, ih]

/-- The head sweep keeps the length of the region. -/
@[simp] theorem length_markFirst (j : Fin (p.deg + 1)) (x : List (Cell p)) :
    (markFirst j x).length = x.length := by
  induction x with
  | nil => rfl
  | cons c x ih => by_cases h : eligible j c <;> simp [markFirst, h, ih]

/-- The head sweep lowers the number of eligible cells by one, if there is one. -/
theorem countP_eligible_markFirst (j : Fin (p.deg + 1)) (x : List (Cell p)) :
    (markFirst j x).countP (eligible j) = x.countP (eligible j) - 1 := by
  induction x with
  | nil => rfl
  | cons c x ih =>
    by_cases h : eligible j c
    · simp [markFirst, h]
    · simp [markFirst, h, ih]

/-- The head sweep of a region without eligible cells changes nothing. -/
theorem markFirst_eq_self (j : Fin (p.deg + 1)) (x : List (Cell p))
    (h : x.countP (eligible j) = 0) : markFirst j x = x := by
  induction x with
  | nil => rfl
  | cons c x ih =>
    by_cases hc : eligible j c
    · simp [hc] at h
    · simp only [List.countP_cons, hc, Bool.false_eq_true, if_false, Nat.add_zero] at h
      simp [markFirst, hc, ih h]

/-- A region has an eligible cell exactly when the number of its eligible cells is positive. -/
theorem any_eligible_eq (j : Fin (p.deg + 1)) (x : List (Cell p)) :
    x.any (eligible j) = decide (0 < x.countP (eligible j)) := by
  rw [Bool.eq_iff_iff]
  simp [List.countP_pos_iff]

/-- Clearing the marks of the loop `j` undoes its head sweep. -/
theorem map_clear_markFirst (j : Fin (p.deg + 1)) (x : List (Cell p)) :
    (markFirst j x).map (setMark · j false) = x.map (setMark · j false) := by
  induction x with
  | nil => rfl
  | cons c x ih => by_cases h : eligible j c <;> simp [markFirst, h, ih]

/-- The head sweep keeps the number of input cells. -/
theorem countP_inp_markFirst (j : Fin (p.deg + 1)) (x : List (Cell p)) :
    (markFirst j x).countP (fun c => c.inp.isSome) = x.countP (fun c => c.inp.isSome) := by
  induction x with
  | nil => rfl
  | cons c x ih =>
    by_cases h : eligible j c
    · simp only [markFirst, h, if_true, List.countP_cons]
      rfl
    · simp only [markFirst, h, Bool.false_eq_true, if_false, List.countP_cons, ih]

/-! ### Regions without marks of the lowest loops -/

/-- `CleanTo k x`: no cell of the region `x` carries a mark of a loop of level below `k`. -/
def CleanTo (k : ℕ) (x : List (Cell p)) : Prop :=
  ∀ c ∈ x, ∀ i : Fin (p.deg + 1), i.val < k → c.mark i = false

/-- A region without marks below `k` has no marks below any `k' ≤ k`. -/
theorem CleanTo.mono {k k' : ℕ} {x : List (Cell p)} (h : CleanTo k x) (hk : k' ≤ k) :
    CleanTo k' x :=
  fun c hc i hi => h c hc i (lt_of_lt_of_le hi hk)

/-- Appending cells beyond the input without marks keeps a region free of marks below `k`. -/
theorem CleanTo.append_pad {k : ℕ} {x : List (Cell p)} (h : CleanTo k x) (m : ℕ) :
    CleanTo k (x ++ List.replicate m (Cell.pad p)) := by
  intro c hc i hi
  rcases List.mem_append.mp hc with hc | hc
  · exact h c hc i hi
  · rw [(List.mem_replicate.mp hc).2]
    rfl

/-- The head sweep of the loop `j` keeps a region free of marks below `k ≤ j`. -/
theorem CleanTo.markFirst {k : ℕ} {x : List (Cell p)} (h : CleanTo k x)
    (j : Fin (p.deg + 1)) (hk : k ≤ j.val) : CleanTo k (markFirst j x) := by
  induction x with
  | nil => exact h
  | cons c x ih =>
    have hx : CleanTo k x := fun d hd => h d (List.mem_cons_of_mem _ hd)
    by_cases hc : eligible j c
    · simp only [SpaceInTime.markFirst, hc, if_true]
      intro d hd i hi
      rcases List.mem_cons.mp hd with rfl | hd
      · rw [setMark_mark_of_ne c (by intro e; rw [e] at hi; omega)]
        exact h c List.mem_cons_self i hi
      · exact hx d hd i hi
    · simp only [SpaceInTime.markFirst, hc, Bool.false_eq_true, if_false]
      intro d hd i hi
      rcases List.mem_cons.mp hd with rfl | hd
      · exact h d List.mem_cons_self i hi
      · exact ih hx d hd i hi

/-- Clearing the marks of the loop `j` does not change a region without marks up to `j`. -/
theorem CleanTo.map_clear {x : List (Cell p)} {j : Fin (p.deg + 1)}
    (h : CleanTo (j.val + 1) x) : x.map (setMark · j false) = x := by
  conv_rhs => rw [← List.map_id x]
  exact List.map_congr_left fun c hc =>
    setMark_false_eq_self c j (h c hc j (Nat.lt_succ_self _))

/-- In a region without marks up to the doubling loop, every cell is eligible for it. -/
theorem CleanTo.countP_eligible_zero {x : List (Cell p)} {j : Fin (p.deg + 1)}
    (h : CleanTo (j.val + 1) x) (hj : j.val = 0) : x.countP (eligible j) = x.length := by
  rw [List.countP_eq_length]
  intro c hc
  simp [eligible, h c hc j (Nat.lt_succ_self _), hj]

/-- In a region without marks up to a loop `j` other than the doubling loop, the eligible
cells are the input cells. -/
theorem CleanTo.countP_eligible_pos {x : List (Cell p)} {j : Fin (p.deg + 1)}
    (h : CleanTo (j.val + 1) x) (hj : j.val ≠ 0) :
    x.countP (eligible j) = x.countP (fun c => c.inp.isSome) := by
  refine List.countP_congr fun c hc => ?_
  simp [eligible, h c hc j (Nat.lt_succ_self _), hj]

end Lax238815Proofs.Alternation.SpaceInTime
