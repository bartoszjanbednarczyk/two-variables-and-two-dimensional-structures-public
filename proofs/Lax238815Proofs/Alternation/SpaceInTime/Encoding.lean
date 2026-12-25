import Lax238815Proofs.Alternation.SpaceInTime.Checks
import Lax434930Proofs.SavitchDefinitions.BoundedConfigurations

/-!
# Configurations of the space-bounded machine as tracks

A configuration of `N` on an input of length `n` whose work head stays within the first `L`
work cells is written on a track of `L` cells: the cell `j` holds the work symbol of the work
cell `j`, the control state if the work head is on the work cell `j`, and a mark if the input
head is at the position `j`. The input track of the region holds, in the cell `j`, the symbol at
the position `j` of the input tape, for `j ≤ n + 1`.

The statements of this file say that this encoding is injective, that the initialisation sweep
writes the encoding of the initial configuration, and that the input track of the laid-out
region is the input track of the input. The correctness of the terminal check is in
`TermCheck`, that of the step check in `StepCheck`.
-/

namespace Lax238815Proofs.Alternation.SpaceInTime

open Lax434930.SpaceMachines Lax434930.PolynomialTime
open Lax434930Proofs.SavitchDefinitions.BoundedConfigurations

variable {N : Machine}

/-- The track of `L` cells that encodes a configuration with at most `L` work cells. -/
def enc {n L : ℕ} (α : Config N n L) : List (Sym N) :=
  List.ofFn fun j : Fin L =>
    ⟨α.tape j, if j = α.workHead then some α.state else none, decide (j.val = α.inputHead.val)⟩

/-- The input track of a region of `L` cells for the input `w`: the symbol at the position `j`
of the input tape in the cell `j ≤ |w| + 1`, and nothing in the other cells. -/
def inputTrack (w : Word) (L : ℕ) : List (Option InputSymbol) :=
  (List.range L).map fun j => if j < w.length + 2 then some (readInput w j) else none

/-- The track of `L` cells that the initialisation sweep writes. -/
def initTrack (N : Machine) (L : ℕ) : List (Sym N) :=
  (List.range L).map fun j => initSym N (decide (j = 0))

/-- The bounded configuration that stands for the initial configuration of `N`. -/
def initConfig (N : Machine) (n L : ℕ) (hL : 0 < L) : Config N n L :=
  ⟨N.start, 0, ⟨0, hL⟩, fun _ => N.blank⟩

/-- The encoding of a configuration with `L` work cells has `L` cells. -/
@[simp] theorem length_enc {n L : ℕ} (α : Config N n L) : (enc α).length = L := by
  simp [enc]

/-- The input track of a region of `L` cells has `L` cells. -/
@[simp] theorem length_inputTrack (w : Word) (L : ℕ) : (inputTrack w L).length = L := by
  simp [inputTrack]

/-- The track written by the initialisation sweep on `L` cells has `L` cells. -/
@[simp] theorem length_initTrack (L : ℕ) : (initTrack N L).length = L := by
  simp [initTrack]

/-- The initial bounded configuration expands to the initial configuration of `N`. -/
theorem expand_initConfig (n L : ℕ) (hL : 0 < L) :
    expand (initConfig N n L hL) = N.initial := by
  simp [expand, initConfig, Machine.initial]

/-- The initialisation sweep writes the encoding of the initial configuration. -/
theorem initTrack_eq_enc (n L : ℕ) (hL : 0 < L) :
    initTrack N L = enc (initConfig N n L hL) := by
  refine List.ext_getElem (by simp) fun j h1 h2 => ?_
  have hj : j < L := by simpa using h1
  by_cases h0 : j = 0
  · subst h0
    simp [initTrack, enc, initConfig, initSym]
  · have : (⟨j, hj⟩ : Fin L) ≠ ⟨0, hL⟩ := fun h => h0 (congrArg Fin.val h)
    simp [initTrack, enc, initConfig, initSym, h0, this, Sym.blank]

/-- The encoding of configurations is injective. -/
theorem enc_injective {n L : ℕ} (hL : n + 2 ≤ L) :
    Function.Injective (enc : Config N n L → List (Sym N)) := by
  intro α β h
  have hf := List.ofFn_injective h
  have hw : α.workHead = β.workHead ∧ α.state = β.state := by
    have := congrArg Sym.head (congrFun hf α.workHead)
    by_cases hh : α.workHead = β.workHead
    · simpa [hh] using this
    · simp [hh] at this
  have hi : α.inputHead = β.inputHead := by
    have hlt : α.inputHead.val < L := lt_of_lt_of_le α.inputHead.isLt hL
    have := congrArg Sym.inHead (congrFun hf ⟨α.inputHead.val, hlt⟩)
    exact Fin.ext (by simpa using this)
  have ht : α.tape = β.tape := funext fun j => congrArg Sym.work (congrFun hf j)
  cases α
  cases β
  simp_all

/-- The input track of the laid-out region is the input track of the input. -/
theorem inpT_laidOut {p : Params} (w : Word) (L : ℕ) (hL : w.length + 2 ≤ L) :
    inpT (laidOut p w L) = inputTrack w L := by
  refine List.ext_getElem? fun j => ?_
  simp only [inpT, laidOut, frame, inputTrack, List.getElem?_map]
  rcases j with _ | j
  · have : 0 < L := by omega
    simp [Cell.leftEnd, Cell.base, readInput, this]
  · rw [List.cons_append, List.getElem?_cons_succ]
    by_cases hjw : j < w.length
    · have h1 : j + 1 < L := by omega
      have h2 : j + 1 < w.length + 2 := by omega
      simp [List.getElem?_append, hjw, h1, h2, Cell.bit, Cell.base, readInput]
    · by_cases hjw' : j = w.length
      · subst hjw'
        have h1 : w.length + 1 < L := by omega
        simp [h1, Cell.rightEnd, Cell.base, readInput]
      · obtain ⟨k, rfl⟩ : ∃ k, j = w.length + (k + 1) := ⟨j - w.length - 1, by omega⟩
        have h2 : ¬ w.length + (k + 1) + 1 < w.length + 2 := by omega
        rw [List.append_assoc, List.getElem?_append_right (by simp)]
        simp only [List.length_map, Nat.add_sub_cancel_left, List.singleton_append,
          List.getElem?_cons_succ, List.getElem?_replicate]
        by_cases h1 : k < L - (w.length + 2)
        · have h3 : w.length + (k + 1) + 1 < L := by omega
          simp [h1, h2, h3, Cell.pad, Cell.base]
        · have h4 : L ≤ w.length + (k + 1) + 1 := by omega
          simp [h1, h4]

end Lax238815Proofs.Alternation.SpaceInTime
