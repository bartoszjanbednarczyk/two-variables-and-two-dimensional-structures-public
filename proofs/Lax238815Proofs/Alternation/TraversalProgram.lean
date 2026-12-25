import Lax238815Proofs.Alternation.Traversal

/-!
# The traversal as a stack program

The complete stack program for an alternating machine `M` and a translation `ι` of the two
bits to letters of `M`. It first copies the input word, translated by `ι`, on the right
stack: the input head runs to the right endmarker and comes back, pushing one letter per
cell, so that the first letter ends on top. The first letter becomes the scanned letter, and
the program then repeats the round of the depth-first traversal (`body`) until it halts.

`program_exec` is the correctness and space statement in the big-step semantics of the
stack language of lax-434930: if `M` works in time `f`, then on every input `w` the program
runs to its end with all stacks shorter than `f |w| + |w| + 3`, and the value it leaves is
true exactly if `M` accepts the translated word.
-/

namespace Lax238815Proofs.Alternation.TimeInSpace

open Lax238815.Machines
open Lax434930.PolynomialTime Lax434930.SpaceMachines
open Lax434930Proofs.SavitchProofs.StackLanguage

variable (M : ATM) (ι : Bool → M.Letter)

/-- The control state at the start of the program. -/
def ctlStart : Ctl M := ⟨.scan, M.init, M.blank, false, none, none, none⟩

/-- The control state while the input is copied, with the letter `r` in the register. -/
def ctlLoad (r : Option M.Letter) : Ctl M := ⟨.load, M.init, M.blank, false, none, r, none⟩

/-- One round of the first loop: the input head moves one cell to the right, and the loop
ends on the right endmarker. -/
def scanBody : Command Stk (StackSymbol M) (Ctl M) :=
  .seq (.move fun _ => .right)
    (.input fun s x => if x = .rightEnd then {s with mode := .load} else s)

/-- One round of the second loop: the input head moves one cell to the left; a bit is
translated to a letter and pushed on the right stack, and the loop ends on the left
endmarker. -/
def loadBody : Command Stk (StackSymbol M) (Ctl M) :=
  .seq (.move fun _ => .left)
    (.seq
      (.input fun s x =>
        match x with
        | .bit v => {s with reg := some (ι v)}
        | .leftEnd => {s with mode := .down, reg := none}
        | .rightEnd => {s with reg := none})
      (.branch (fun s => s.reg.isSome)
        (.push (fun _ => .right) (fun s => .inl (s.reg.getD M.blank))) .skip))

/-- The first letter of the input becomes the scanned letter. -/
def firstCode : Command Stk (StackSymbol M) (Ctl M) :=
  .pop (fun _ => .right) (fun s o => {s with a := (letterOf o).getD M.blank})

/-- The whole program: move the input head to the right endmarker; copy the input, letter by
letter from right to left, on the right stack; take the first letter as the scanned one; and
repeat the round of the traversal until it halts. -/
noncomputable def program : Command Stk (StackSymbol M) (Ctl M) :=
  .seq (.loop (fun s => decide (s.mode = .scan)) (scanBody M))
    (.seq (.loop (fun s => decide (s.mode = .load)) (loadBody M ι))
      (.seq (firstCode M) (.loop (fun s => decide (s.mode ≠ .halt)) (body M))))

variable {M}

/-- The data at the start of the program. -/
lemma conf_start :
    (⟨ctlStart M, 0, fun _ => []⟩ : Data Stk (StackSymbol M) (Ctl M)) =
      conf (ctlStart M) 0 [] [] [] := by
  simp only [conf]
  congr 1
  funext k
  cases k <;> rfl

/-- The invariant of the two loops that copy the input: the phase is `m`, the input head is
in range, and every stack has at most `n` symbols. -/
def LoadInv (w : Word) (m : Mode) (n : ℕ) (d : Data Stk (StackSymbol M) (Ctl M)) : Prop :=
  d.state.mode = m ∧ d.inputHead ≤ w.length + 1 ∧ ∀ k, (d.store k).length ≤ n

section Loading

variable (w : Word)

/-- A round of the first loop that moves the input head onto an input cell: the phase stays
`scan`. -/
lemma scan_step_lt (j : ℕ) (hj : j < w.length) :
    eff w (scanBody M) (conf (ctlStart M) j [] [] []) = conf (ctlStart M) (j + 1) [] [] [] := by
  have hr : readInput w (j + 1) = .bit w[j] := by simp [readInput, hj]
  have hm : min (j + 1) (w.length + 1) = j + 1 := by omega
  simp [scanBody, eff, Move.apply, hr, hm]

/-- The round of the first loop that reaches the right endmarker. -/
lemma scan_step_eq :
    eff w (scanBody M) (conf (ctlStart M) w.length [] [] []) =
      conf (ctlLoad M none) (w.length + 1) [] [] [] := by
  have hr : readInput w (w.length + 1) = .rightEnd := by simp [readInput]
  simp [scanBody, eff, Move.apply, hr, ctlStart, ctlLoad]

/-- The first loop moves the input head to the right endmarker. -/
lemma reach_scan (m j : ℕ) (hj : j + m = w.length) :
    Reach (eff w (scanBody M)) (LoadInv w .scan 0) (conf (ctlStart M) j [] [] [])
      (conf (ctlLoad M none) (w.length + 1) [] [] []) := by
  have hinv : ∀ j, j ≤ w.length → LoadInv w .scan 0 (conf (ctlStart M) j [] [] []) := by
    intro j hj
    refine ⟨rfl, by simp; omega, fun k => ?_⟩
    cases k <;> simp
  induction m generalizing j with
  | zero =>
    have hj' : j = w.length := by omega
    subst hj'
    have h := Reach.single (step := eff w (scanBody M)) (hinv _ le_rfl)
    rwa [scan_step_eq] at h
  | succ m ih =>
    have h := Reach.single (step := eff w (scanBody M)) (hinv j (by omega))
    rw [scan_step_lt w j (by omega)] at h
    exact h.trans (ih (j + 1) (by omega))

/-- A round of the second loop on an input cell: its letter is pushed. -/
lemma load_step_bit (j : ℕ) (hj : j < w.length) (r : Option M.Letter) (R : List M.Letter) :
    eff w (loadBody M ι) (conf (ctlLoad M r) (j + 2) [] R []) =
      conf (ctlLoad M (some (ι w[j]))) (j + 1) [] (ι w[j] :: R) [] := by
  have hr : readInput w (j + 1) = .bit w[j] := by simp [readInput, hj]
  have hm : min (j + 1) (w.length + 1) = j + 1 := by omega
  simp [loadBody, eff, Move.apply, hr, hm, ctlLoad]

/-- The round of the second loop that reaches the left endmarker. -/
lemma load_step_end (r : Option M.Letter) (R : List M.Letter) :
    eff w (loadBody M ι) (conf (ctlLoad M r) 1 [] R []) =
      conf (ctlDown M.init M.blank) 0 [] R [] := by
  simp [loadBody, eff, Move.apply, readInput, ctlLoad, ctlDown]

/-- The second loop copies the input on the right stack, first letter on top. -/
lemma reach_load (j : ℕ) (hj : j ≤ w.length) (r : Option M.Letter) :
    Reach (eff w (loadBody M ι)) (LoadInv w .load w.length)
      (conf (ctlLoad M r) (j + 1) [] ((w.drop j).map ι) [])
      (conf (ctlDown M.init M.blank) 0 [] (w.map ι) []) := by
  have hinv : ∀ (j : ℕ) (r : Option M.Letter), j ≤ w.length →
      LoadInv w .load w.length (conf (ctlLoad M r) (j + 1) [] ((w.drop j).map ι) []) := by
    intro j r hj
    refine ⟨rfl, by simpa using hj, fun k => ?_⟩
    cases k <;> simp
  induction j generalizing r with
  | zero =>
    have h := Reach.single (step := eff w (loadBody M ι)) (hinv 0 r hj)
    rw [load_step_end] at h
    simpa using h
  | succ j ih =>
    have h := Reach.single (step := eff w (loadBody M ι)) (hinv (j + 1) r hj)
    rw [load_step_bit ι w j (by omega)] at h
    have hd : (w.drop j).map ι = ι w[j] :: (w.drop (j + 1)).map ι := by
      rw [List.drop_eq_getElem_cons (by omega : j < w.length), List.map_cons]
    rw [← hd] at h
    exact h.trans (ih (by omega) _)

/-- Taking the first letter of the copied input as the scanned letter. -/
lemma first_step (u : List M.Letter) :
    eff w (firstCode M) (conf (ctlDown M.init M.blank) 0 [] u []) =
      conf (ctlDown M.init (u.head?.getD M.blank)) 0 [] u.tail [] := by
  simp [firstCode, eff, ctlDown]

end Loading

/-- The first loop has a loop-free body. -/
lemma straight_scanBody : Straight (scanBody M) := by simp [scanBody, Straight]

/-- The second loop has a loop-free body. -/
lemma straight_loadBody : Straight (loadBody M ι) := by simp [loadBody, Straight]

/-- The data `conf` respects a bound that exceeds the lengths of its three stacks. -/
lemma good_conf {w : Word} {B : ℕ} (s : Ctl M) {i : ℕ} {L R : List M.Letter}
    {P : List (Frame M)} (hi : i ≤ w.length + 1) (hL : L.length < B) (hR : R.length < B)
    (hP : P.length < B) : Good w B (conf s i L R P) := by
  refine ⟨hi, fun k => ?_⟩
  cases k <;> simpa

/-- The program on the input `w`, for a machine that works in time `f`: with every stack
kept shorter than `f |w| + |w| + 3`, the program runs to its end, and the value it leaves
is true exactly if the machine accepts the word `w` translated letter by letter. -/
theorem program_exec {f : ℕ → ℕ} (hM : M.WorksInTime f) (w : Word) :
    ∃ e, Exec w (f w.length + w.length + 3) (program M ι) ⟨ctlStart M, 0, fun _ => []⟩ e ∧
      (e.state.b = true ↔ M.Accepts (w.map ι)) := by
  have hu : (w.map ι).length = w.length := List.length_map _
  have hut : (w.map ι).tail.length ≤ w.length := by
    rw [List.length_tail, hu]
    omega
  refine ⟨conf (ctlHalt M.init ((w.map ι).head?.getD M.blank)
    (evalC M (f w.length) (zconf M 0 M.init [] ((w.map ι).head?.getD M.blank) (w.map ι).tail)))
    0 [] (w.map ι).tail [], ?_, ?_⟩
  · rw [conf_start]
    have h₁ : Exec w (f w.length + w.length + 3)
        (.loop (fun s => decide (s.mode = .scan)) (scanBody M))
        (conf (ctlStart M) 0 [] [] []) (conf (ctlLoad M none) (w.length + 1) [] [] []) := by
      refine loop_of_reach w _ _ _ straight_scanBody (LoadInv w .scan 0) ?_
        (reach_scan w w.length 0 (by omega)) (.loop_false _ _ _ ?_ (by simp [ctlLoad]))
      · intro d hd
        refine ⟨by simp [hd.1], hd.2.1, fun k => ?_⟩
        have := hd.2.2 k
        simp only [scanBody, pushes]
        omega
      · exact good_conf _ le_rfl (by simp) (by simp) (by simp)
    have h₂ : Exec w (f w.length + w.length + 3)
        (.loop (fun s => decide (s.mode = .load)) (loadBody M ι))
        (conf (ctlLoad M none) (w.length + 1) [] [] [])
        (conf (ctlDown M.init M.blank) 0 [] (w.map ι) []) := by
      have hr := reach_load ι w w.length le_rfl none
      rw [List.drop_length, List.map_nil] at hr
      refine loop_of_reach w _ _ _ (straight_loadBody ι) (LoadInv w .load w.length) ?_ hr
        (.loop_false _ _ _ ?_ (by simp [ctlDown]))
      · intro d hd
        refine ⟨by simp [hd.1], hd.2.1, fun k => ?_⟩
        have := hd.2.2 k
        simp only [loadBody, pushes]
        omega
      · exact good_conf _ (by omega) (by simp) (by rw [hu]; omega) (by simp)
    have h₃ : Exec w (f w.length + w.length + 3) (firstCode M)
        (conf (ctlDown M.init M.blank) 0 [] (w.map ι) [])
        (conf (ctlDown M.init ((w.map ι).head?.getD M.blank)) 0 [] (w.map ι).tail []) := by
      have h := (exec_eff w (f w.length + w.length + 3) (firstCode M)
        (by simp [firstCode, Straight])
        (conf (ctlDown M.init M.blank) 0 [] (w.map ι) []) (by simp) (fun k => by
          simpa [firstCode, pushes] using
            (good_conf (w := w) (ctlDown M.init M.blank) (i := 0) (L := []) (R := w.map ι) (P := [])
              (by omega) (by simp) (by rw [hu]; omega) (by simp)).2 k)).1
      rwa [first_step] at h
    have h₄ : Exec w (f w.length + w.length + 3)
        (.loop (fun s => decide (s.mode ≠ .halt)) (body M))
        (conf (ctlDown M.init ((w.map ι).head?.getD M.blank)) 0 [] (w.map ι).tail [])
        (conf (ctlHalt M.init ((w.map ι).head?.getD M.blank) (evalC M (f w.length)
          (zconf M 0 M.init [] ((w.map ι).head?.getD M.blank) (w.map ι).tail)))
          0 [] (w.map ι).tail []) := by
      have hb : Bounded M (f w.length)
          (zconf M 0 M.init [] ((w.map ι).head?.getD M.blank) (w.map ι).tail) := by
        rw [← initial_eq_zconf, ← hu]
        exact bounded_initial hM _
      have hr := reach_eval w 0 (f w.length) 0 M.init [] ((w.map ι).head?.getD M.blank)
        (w.map ι).tail [] hb
      have hlast := Reach.single (step := eff w (body M))
        (I := Invariant 0 (([] : List M.Letter).length + f w.length)
          ((w.map ι).tail.length + f w.length) (([] : List (Frame M)).length + f w.length))
        (d := conf (ctlUp M.init ((w.map ι).head?.getD M.blank) (evalC M (f w.length)
          (zconf M 0 M.init [] ((w.map ι).head?.getD M.blank) (w.map ι).tail)))
          0 [] (w.map ι).tail [])
        (invariant_conf.mpr ⟨by simp [ctlUp], by simp, by simp, by simp⟩)
      rw [step_up_halt] at hlast
      refine loop_of_reach w _ _ _ (straight_body M) _ ?_ (hr.trans hlast)
        (.loop_false _ _ _ ?_ (by simp [ctlHalt]))
      · intro d hd
        obtain ⟨hi, hm, hl, hr, hp⟩ := hd
        refine ⟨by simpa using hm, by omega, fun k => ?_⟩
        rw [pushes_body]
        simp only [List.length_nil] at hl hp
        cases k <;> omega
      · exact good_conf _ (by omega) (by simp) (by omega) (by simp)
    exact .seq h₁ (.seq h₂ (.seq h₃ h₄))
  · rw [accepts_iff_evalC hM, initial_eq_zconf, hu]
    simp [ctlHalt]

end Lax238815Proofs.Alternation.TimeInSpace
