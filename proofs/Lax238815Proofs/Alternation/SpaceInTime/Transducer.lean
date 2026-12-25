import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic

/-!
# Letter-to-letter transducers

One sweep of a sweeping machine over its region applies a finite-state letter-to-letter
transducer to the region: in every state and on every cell the transducer offers finitely many
pairs of a new state and a new content of the cell. This file defines transducers and their runs
on lists of cells, the deterministic transducers given by a function (Mealy machines), and the
transducers that guess one value for every cell.
-/

namespace Lax238815Proofs.Alternation.SpaceInTime

/-- A letter-to-letter transducer on cells of type `C`: finitely many states, an initial state,
and for every state and cell the list of possible pairs of a new state and a new cell. -/
structure Transducer (C : Type) where
  /-- The states. -/
  S : Type
  [finS : Fintype S]
  /-- The initial state. -/
  init : S
  /-- The possible pairs of a new state and a new cell. -/
  step : S → C → List (S × C)

attribute [instance] Transducer.finS

namespace Transducer

variable {C : Type}

/-- `T.Run s x s' y`: started in the state `s`, the transducer can read the list `x` cell by
cell, write the list `y`, and end in the state `s'`. -/
inductive Run (T : Transducer C) : T.S → List C → T.S → List C → Prop
  | nil (s : T.S) : Run T s [] s []
  | cons {s s₁ s' : T.S} {c c' : C} {x y : List C} :
      (s₁, c') ∈ T.step s c → Run T s₁ x s' y → Run T s (c :: x) s' (c' :: y)

/-- `T.Runs x s y`: from its initial state the transducer can turn `x` into `y` and end in
the state `s`. -/
def Runs (T : Transducer C) (x : List C) (s : T.S) (y : List C) : Prop :=
  T.Run T.init x s y

variable {T : Transducer C}

/-- A run on the empty list changes neither the state nor the list. -/
@[simp] theorem run_nil_iff {s s' : T.S} {y : List C} :
    T.Run s [] s' y ↔ s' = s ∧ y = [] := by
  constructor
  · rintro ⟨⟩
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact .nil _

/-- A run on a nonempty list is a step on the first cell followed by a run on the rest. -/
theorem run_cons_iff {s s' : T.S} {c : C} {x y : List C} :
    T.Run s (c :: x) s' y ↔
      ∃ s₁ c' y', (s₁, c') ∈ T.step s c ∧ T.Run s₁ x s' y' ∧ y = c' :: y' := by
  constructor
  · rintro ⟨⟩
    exact ⟨_, _, _, ‹_›, ‹_›, rfl⟩
  · rintro ⟨s₁, c', y', h, hr, rfl⟩
    exact .cons h hr

/-! ### Deterministic transducers -/

/-- The run of a Mealy machine `f` from the state `s` on a list: the final state and the
output list. -/
def mealyRun {S : Type} (f : S → C → S × C) : S → List C → S × List C
  | s, [] => (s, [])
  | s, c :: x => ((mealyRun f (f s c).1 x).1, (f s c).2 :: (mealyRun f (f s c).1 x).2)

/-- The deterministic transducer of a Mealy machine: in the state `s` on the cell `c` it moves
to the state `(f s c).1` and writes `(f s c).2`. -/
abbrev mealy {S : Type} [Fintype S] (init : S) (f : S → C → S × C) : Transducer C where
  S := S
  init := init
  step s c := [f s c]

/-- The runs of a Mealy machine are given by `mealyRun`. -/
theorem mealy_run_iff {S : Type} [Fintype S] (init : S) (f : S → C → S × C) (s s' : S)
    (x y : List C) : (mealy init f).Run s x s' y ↔ (s', y) = mealyRun f s x := by
  induction x generalizing s y with
  | nil => simp [mealyRun]
  | cons c x ih =>
    simp only [run_cons_iff, List.mem_singleton, mealyRun]
    constructor
    · rintro ⟨s₁, c', y', h, hr, rfl⟩
      obtain ⟨rfl, rfl⟩ : s₁ = (f s c).1 ∧ c' = (f s c).2 := by
        simpa [Prod.ext_iff] using h
      have := (ih _ _).mp hr
      simp [Prod.ext_iff] at this ⊢
      exact this
    · intro h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨(f s c).1, (f s c).2, _, rfl, (ih _ _).mpr rfl, rfl⟩

/-- The runs of a Mealy machine from its initial state. -/
theorem mealy_runs_iff {S : Type} [Fintype S] (init : S) (f : S → C → S × C) (s : S)
    (x y : List C) : (mealy init f).Runs x s y ↔ (s, y) = mealyRun f init x :=
  mealy_run_iff init f init s x y

/-- The output of a Mealy machine is as long as its input. -/
@[simp] theorem mealyRun_length {S : Type} (f : S → C → S × C) (s : S) (x : List C) :
    (mealyRun f s x).2.length = x.length := by
  induction x generalizing s with
  | nil => rfl
  | cons c x ih => simp [mealyRun, ih]

/-- A Mealy machine without state applies a function to every cell. -/
theorem mealyRun_map (g : C → C) (x : List C) :
    mealyRun (fun (_ : Unit) c => ((), g c)) () x = ((), x.map g) := by
  induction x with
  | nil => rfl
  | cons c x ih => simp [mealyRun, ih]

/-! ### Guessing transducers -/

/-- The transducer that, on every cell `c`, chooses a value `g` from the list `opts` and
writes `f c g`. It has a single state. -/
abbrev guess {G : Type} (opts : List G) (f : C → G → C) : Transducer C where
  S := Unit
  init := ()
  step _ c := opts.map fun g => ((), f c g)

/-- The runs of a guessing transducer: one value of `opts` is chosen for every cell. -/
theorem guess_run_iff {G : Type} (opts : List G) (f : C → G → C) (x y : List C) :
    (guess opts f).Run () x () y ↔
      ∃ g : List G, g.length = x.length ∧ (∀ a ∈ g, a ∈ opts) ∧ y = List.zipWith f x g := by
  induction x generalizing y with
  | nil =>
    simp only [run_nil_iff, true_and, List.length_nil, List.length_eq_zero_iff]
    constructor
    · rintro rfl
      exact ⟨[], rfl, by simp, rfl⟩
    · rintro ⟨g, rfl, -, rfl⟩
      rfl
  | cons c x ih =>
    simp only [run_cons_iff, List.mem_map, Prod.mk.injEq, true_and, ih]
    constructor
    · rintro ⟨-, c', y', ⟨a, ha, rfl⟩, ⟨g, hg, hm, rfl⟩, rfl⟩
      exact ⟨a :: g, by simp [hg], by simpa [ha] using hm, rfl⟩
    · rintro ⟨g, hg, hm, rfl⟩
      cases g with
      | nil => simp at hg
      | cons a g =>
        simp only [List.mem_cons, forall_eq_or_imp] at hm
        exact ⟨(), f c a, _, ⟨a, hm.1, rfl⟩, ⟨g, by simpa using hg, hm.2, rfl⟩, rfl⟩

end Transducer

end Lax238815Proofs.Alternation.SpaceInTime
