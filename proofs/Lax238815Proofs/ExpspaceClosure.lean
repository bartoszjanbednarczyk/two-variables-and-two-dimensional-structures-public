import Lax238815Proofs.SpaceBridge
import Lax238815Proofs.PolyTimeIteration
import Lax238815Proofs.NondeterministicSpace
import Lax238815Proofs.TimeToTiling.Runs

/-!
# Exponential space is closed under polynomial-time reductions

If `B` is in `ExpSpace` (in `NExpSpace`) and `g` is computable in polynomial time, then the
preimage of `B` under `g` is in `ExpSpace` (in `NExpSpace`) (`mem_EXPSPACE_preimage`,
`mem_NEXPSPACE_preimage`). Every language that reduces to `B` in polynomial time is such a
preimage, so it is in the same class (`mem_EXPSPACE_of_reduces`, `mem_NEXPSPACE_of_reduces`).

No machine is composed by hand. The runs of a machine `M` for `B` on `g(w)` are written as the
walks of `Lax238815Proofs.SpaceBridge.nexpspace_of_walk_comp` with the translation `g`. A
configuration is a word with one letter for every cell of the input `g(w)` with its two
endmarkers and for each of the first `L` cells of the work tape: the letter under the input
head is marked, and the letter under the work head carries the state (`cfg`). The word is
coded in binary, every letter as a block of `|Letter M|` bits with a single `1` (`enc`, `dec`).
An action changes the word only next to the heads, so the word after it is a window of three
letters, followed by a new blank cell if the work head leaves the last one to the right
(`next`, `next_cfg`). The start, step and final tests are computable in polynomial time
(`polyTime_startTest`, `polyTime_stepTest`, `polyTime_finalTest`). A run gives a walk
(`walk_of_run`), and a walk whose last word passes the final test gives an accepting run
(`accepts_of_walk`). The words of the walk have at most
`|Letter M| (|g(w)| + 2 + 2 ^ p(|g(w)|))` bits, which is at most `2 ^ q(|w|)` for a polynomial
`q`, since `|g(w)|` is polynomial in `|w|`. So the walk lemma puts the preimage in `NExpSpace`.
For `ExpSpace`, the deterministic machine for `B` is first read as a nondeterministic one
(`expspace_subset_nexpspace`); Savitch's theorem, as proved in
`Lax238815Proofs.NondeterministicSpace`, then brings the preimage back to `ExpSpace`.
-/

namespace Lax238815Proofs.ExpspaceClosure

open Lax434930.PolynomialTime Lax434930.SpaceMachines Lax434930.SpaceBounds
open Lax434930.Certificates Lax238815.DecisionProblems Lax238815.PolynomialTime
open Lax238815Proofs.PolyTimeBasics Lax238815Proofs.PolyTimeClosure
open Lax238815Proofs.PolyTimeIteration Lax238815Proofs.SpaceBridge

noncomputable section

/-! ### Windows of three letters -/

section Window

variable {α β : Type}

/-- The word whose `i`-th letter is the value of `r` at the letter before the `i`-th, the
`i`-th letter and the letter after it, where a missing neighbour is `none`. -/
def window (r : Option α → α → Option α → β) (u : List α) : List β :=
  List.zipWith (fun pc nx => r pc.1 pc.2 nx) (List.zip (none :: u.map some) u)
    (u.tail.map some ++ [none])

/-- A window has as many letters as the word. -/
theorem length_window (r : Option α → α → Option α → β) (u : List α) :
    (window r u).length = u.length := by
  cases u <;> simp [window]

/-- The `i`-th letter of a window is the value of the rule at the `i`-th letter and its
neighbours. -/
theorem getElem_window (r : Option α → α → Option α → β) (u : List α) (i : ℕ)
    (hi : i < (window r u).length) :
    (window r u)[i] =
      r (if i = 0 then none else u[i - 1]?) (u[i]'(by rwa [length_window] at hi)) u[i + 1]? := by
  have hu : i < u.length := by rwa [length_window] at hi
  simp only [window, List.getElem_zipWith, List.getElem_zip]
  congr 1
  · rcases i with _ | i
    · simp
    · simp
  · rcases u with _ | ⟨a, u⟩
    · simp at hu
    · simp only [List.tail_cons]
      by_cases h : i < u.length
      · rw [List.getElem_append_left (by simpa using h)]
        simp [h]
      · rw [List.getElem_append_right (by simpa using h)]
        simp at hu
        simp
        omega

/-- A window is computable in polynomial time: it zips the word with its two shifts. -/
theorem polyTime_window [Fintype α] (r : Option α → α → Option α → β) :
    PolyTime (window r) := by
  exact polyTime_zipWith (fun pc nx => r pc.1 pc.2 nx)
    (polyTime_zip (polyTime_cons none (polyTime_map some)) polyTime_id)
    (polyTime_append_const (polyTime_comp polyTime_tail (polyTime_map some)) [none])

end Window

/-! ### Letters of a finite alphabet as blocks of bits -/

section Blocks

variable {α : Type} [Fintype α]

/-- The code of a letter: the block of `|α|` bits with a single `1`, at the place of the
letter. -/
def code (a : α) : Word :=
  List.ofFn fun i : Fin (Fintype.card α) => decide (i = Fintype.equivFin α a)

/-- A code has `|α|` bits. -/
theorem length_code (a : α) : (code a).length = Fintype.card α := by
  simp [code]

/-- Different letters have different codes. -/
theorem code_injective : Function.Injective (code : α → Word) := by
  intro a b h
  have h' := congrArg (fun u : Word => u[(Fintype.equivFin α a : ℕ)]?) h
  simp only [code, List.getElem?_ofFn] at h'
  simp at h'
  exact h'

/-- The letter of a block, as a word of at most one letter. -/
def uncode (u : Word) : List α :=
  if h : ∃ a : α, code a = u then [Classical.choose h] else []

/-- Reading the code of a letter gives the letter. -/
theorem uncode_code (a : α) : uncode (code a) = [a] := by
  have h : ∃ b : α, code b = code a := ⟨a, rfl⟩
  rw [uncode, dif_pos h, code_injective (Classical.choose_spec h)]

/-- The binary word of a word over `α`: the codes of its letters. -/
def enc (u : List α) : Word := u.flatMap code

/-- The word over `α` read from a binary word, block by block: a block that is the code of a
letter gives the letter, and any other block, an incomplete last one included, is dropped. -/
def dec (c : Word) : List α := (blocksOfWidth (Fintype.card α) c).flatMap uncode

/-- The binary word of a word has `|α|` bits for every letter. -/
theorem length_enc (u : List α) : (enc u).length = Fintype.card α * u.length := by
  induction u with
  | nil => simp [enc]
  | cons a u ih =>
    simp only [enc, List.flatMap_cons, List.length_append, length_code] at ih ⊢
    rw [ih, List.length_cons]
    ring

/-- Reading the binary word of a word gives the word. -/
theorem dec_enc [Nonempty α] (u : List α) : dec (enc u) = u := by
  have hk : Fintype.card α ≠ 0 := Fintype.card_ne_zero
  have h := blocksOfWidth_flatten hk (u.map code) (by simp [length_code])
  have he : u.flatMap code = (u.map code).flatten := List.flatMap_def
  rw [dec, enc, he, h, List.flatMap_map]
  simp [uncode_code]

/-- Coding a word is computable in polynomial time. -/
theorem polyTime_enc : PolyTime (enc : List α → Word) := polyTime_flatMap code

/-- Reading a binary word block by block is computable in polynomial time. -/
theorem polyTime_dec : PolyTime (dec : Word → List α) :=
  polyTime_flatMap_blocksOfWidth _ uncode

end Blocks

/-! ### Configurations as words -/

section Configurations

variable (M : Machine)

/-- The letters of the word of a configuration: a cell of the input with a mark for the input
head, or a cell of the work tape with the state if the work head is there. -/
abbrev Letter := (InputSymbol × Bool) ⊕ (M.Γ × Option M.Q)

/-- The `i`-th letter of the word of the configuration `C` on the input `x`: the first
`|x| + 2` letters are the cells of the input with its endmarkers, the others the cells of the
work tape. -/
def letter (x : Word) (C : M.Config) (i : ℕ) : Letter M :=
  if i < x.length + 2 then .inl (readInput x i, decide (i = C.inputHead))
  else .inr (C.tape (i - (x.length + 2)),
    if i - (x.length + 2) = C.workHead then some C.state else none)

/-- The word of the configuration `C` on the input `x` with the first `L` cells of the work
tape. -/
def cfg (x : Word) (L : ℕ) (C : M.Config) : List (Letter M) :=
  (List.range (x.length + 2 + L)).map (letter M x C)

/-- The configuration `C` fits into the word with `L` work cells: the input head is on the
input, the work head on one of the `L` cells, and the cells from the `L`-th on are blank. -/
def Fits (x : Word) (L : ℕ) (C : M.Config) : Prop :=
  C.inputHead ≤ x.length + 1 ∧ C.workHead < L ∧ ∀ j, L ≤ j → C.tape j = M.blank

variable {M}

/-- The letter is a cell of the input that carries the mark of the input head. -/
def markedIn : Option (Letter M) → Bool
  | some (.inl (_, m)) => m
  | _ => false

/-- The letter is a cell of the input. -/
def isIn : Option (Letter M) → Bool
  | some (.inl _) => true
  | _ => false

/-- The letter is a cell of the work tape. -/
def isWk : Option (Letter M) → Bool
  | some (.inr _) => true
  | _ => false

/-- The letter is the cell of the work tape under the work head. -/
def headWk : Option (Letter M) → Bool
  | some (.inr (_, some _)) => true
  | _ => false

/-- The new mark of a cell of the input, from the move of the input head, the mark of the
previous letter and whether it is a cell of the input, its own mark, and the mark of the next
letter and whether it is a cell of the input. -/
def inMark : Move → Bool → Bool → Bool → Bool → Bool → Bool
  | .stay, _, _, m, _, _ => m
  | .right, pm, _, m, _, ni => pm || (m && !ni)
  | .left, _, pi, m, nm, _ => nm || (m && !pi)

/-- The work head stays on its cell, given whether the previous letter is a cell of the work
tape: it does not move, or it moves left from the first work cell. -/
def headStays : Move → Bool → Bool
  | .stay, _ => true
  | .left, pw => !pw
  | .right, _ => false

/-- The work head arrives at a cell from one of its neighbours. -/
def arrives : Move → Bool → Bool → Bool
  | .stay, _, _ => false
  | .left, _, hn => hn
  | .right, hp, _ => hp

/-- The letter after the action `a`, from the letter and its two neighbours. -/
def rule (a : Action M.Γ M.Q) (prev : Option (Letter M)) :
    Letter M → Option (Letter M) → Letter M
  | .inl (s, m), nx => .inl (s, inMark a.inputMove (markedIn prev) (isIn prev) m
      (markedIn nx) (isIn nx))
  | .inr (_, some _), _ => .inr (a.write,
      if headStays a.workMove (isWk prev) then some a.state else none)
  | .inr (g, none), nx => .inr (g,
      if arrives a.workMove (headWk prev) (headWk nx) then some a.state else none)

/-- The new cell after the last one, if the work head leaves the last cell to the right. -/
def extraOf (a : Action M.Γ M.Q) (o : Option (Letter M)) : List (Letter M) :=
  if a.workMove = .right ∧ headWk o = true then [.inr (M.blank, some a.state)] else []

/-- The word after the action `a`: the window of `rule a`, followed by a new work cell under
the work head if the head leaves the last letter to the right (`extraOf`). -/
def next (a : Action M.Γ M.Q) (u : List (Letter M)) : List (Letter M) :=
  window (rule a) u ++ extraOf a u.reverse.head?

section Lemmas

variable {x : Word} {L : ℕ} {C : M.Config}

/-- The letters of the word of a configuration. -/
theorem getElem?_cfg (x : Word) (L : ℕ) (C : M.Config) (k : ℕ) :
    (cfg M x L C)[k]? = if k < x.length + 2 + L then some (letter M x C k) else none := by
  split_ifs with h <;> simp [cfg, h]

/-- The word of a configuration has `|x| + 2 + L` letters. -/
theorem length_cfg (x : Word) (L : ℕ) (C : M.Config) :
    (cfg M x L C).length = x.length + 2 + L := by
  simp [cfg]

/-- Whether a letter of a configuration carries the mark of the input head. -/
theorem markedIn_letter (k : ℕ) :
    markedIn (some (letter M x C k)) = decide (k < x.length + 2 ∧ k = C.inputHead) := by
  unfold letter; split_ifs <;> simp_all [markedIn]

/-- Whether a letter of a configuration is a cell of the input. -/
theorem isIn_letter (k : ℕ) : isIn (some (letter M x C k)) = decide (k < x.length + 2) := by
  unfold letter; split_ifs <;> simp_all [isIn]

/-- Whether a letter of a configuration is a cell of the work tape. -/
theorem isWk_letter (k : ℕ) : isWk (some (letter M x C k)) = decide (¬ k < x.length + 2) := by
  unfold letter; split_ifs <;> simp_all [isWk]

/-- Whether a letter of a configuration is the cell under the work head. -/
theorem headWk_letter (k : ℕ) : headWk (some (letter M x C k)) =
    decide (¬ k < x.length + 2 ∧ k - (x.length + 2) = C.workHead) := by
  unfold letter; split_ifs <;> simp_all [headWk]

/-- `markedIn_letter` for a neighbour that may be missing. -/
theorem markedIn_ite (c : Prop) [Decidable c] (k : ℕ) :
    markedIn (if c then some (letter M x C k) else none) =
      decide (c ∧ k < x.length + 2 ∧ k = C.inputHead) := by
  split_ifs with h
  · rw [markedIn_letter]; simp [h]
  · simp [h, markedIn]

/-- `isIn_letter` for a neighbour that may be missing. -/
theorem isIn_ite (c : Prop) [Decidable c] (k : ℕ) :
    isIn (if c then some (letter M x C k) else none) = decide (c ∧ k < x.length + 2) := by
  split_ifs with h
  · rw [isIn_letter]; simp [h]
  · simp [h, isIn]

/-- `isWk_letter` for a neighbour that may be missing. -/
theorem isWk_ite (c : Prop) [Decidable c] (k : ℕ) :
    isWk (if c then some (letter M x C k) else none) = decide (c ∧ ¬ k < x.length + 2) := by
  split_ifs with h
  · rw [isWk_letter]; simp [h]
  · simp [h, isWk]

/-- `headWk_letter` for a neighbour that may be missing. -/
theorem headWk_ite (c : Prop) [Decidable c] (k : ℕ) :
    headWk (if c then some (letter M x C k) else none) =
      decide (c ∧ ¬ k < x.length + 2 ∧ k - (x.length + 2) = C.workHead) := by
  split_ifs with h
  · rw [headWk_letter]; simp [h]
  · simp [h, headWk]

/-- Two definitions by cases with the same values and equivalent conditions agree. -/
theorem ite_some_congr {β : Type} {P Q : Prop} [Decidable P] [Decidable Q] (b : β)
    (h : P ↔ Q) : (if P then some b else none) = if Q then some b else none := by
  by_cases hq : Q <;> simp [hq, h]

/-- The rule of an action turns every letter of the word of a configuration, with its
neighbours, into the letter of the configuration after the action. -/
theorem rule_letter (a : Action M.Γ M.Q) (hC : Fits M x L C) (i : ℕ)
    (hi : i < x.length + 2 + L) :
    rule a (if i = 0 then none else (cfg M x L C)[i - 1]?) (letter M x C i)
      (cfg M x L C)[i + 1]? = letter M x (M.execute x C a) i := by
  obtain ⟨hih, hwh, -⟩ := hC
  have hp : (if i = 0 then none else (cfg M x L C)[i - 1]?) =
      if i ≠ 0 then some (letter M x C (i - 1)) else none := by
    by_cases h : i = 0
    · simp [h]
    · rw [if_neg h, if_pos h, getElem?_cfg, if_pos (by omega)]
  rw [hp, getElem?_cfg]
  obtain ⟨q', w', im, wm⟩ := a
  by_cases hin : i < x.length + 2
  · have hcur : letter M x C i = .inl (readInput x i, decide (i = C.inputHead)) := by
      simp [letter, hin]
    rw [hcur]
    simp only [rule]
    have hl : letter M x (M.execute x C ⟨q', w', im, wm⟩) i =
        .inl (readInput x i, decide (i = min (im.apply C.inputHead) (x.length + 1))) := by
      rw [letter, if_pos hin]; rfl
    rw [hl]
    simp only [markedIn_ite, isIn_ite]
    congr 2
    cases im <;>
      simp only [inMark, Move.apply, ← decide_not, ← Bool.decide_and, ← Bool.decide_or] <;>
      exact decide_eq_decide.mpr (by omega)
  · by_cases hh : i - (x.length + 2) = C.workHead
    · have hcur : letter M x C i = .inr (C.tape (i - (x.length + 2)), some C.state) := by
        simp [letter, hin, hh]
      rw [hcur]
      simp only [rule, isWk_ite]
      have hl : letter M x (M.execute x C ⟨q', w', im, wm⟩) i =
          .inr (w', if i - (x.length + 2) = wm.apply C.workHead then some q' else none) := by
        simp [letter, hin, Machine.execute, hh]
      rw [hl]
      congr 2
      cases wm <;> simp only [headStays, Move.apply, ← decide_not, decide_eq_true_eq] <;>
        exact ite_some_congr _ (by
          (try simp only [Bool.false_eq_true, false_iff, true_iff]); omega)
    · have hcur : letter M x C i = .inr (C.tape (i - (x.length + 2)), none) := by
        simp [letter, hin, hh]
      rw [hcur]
      simp only [rule, headWk_ite]
      have hl : letter M x (M.execute x C ⟨q', w', im, wm⟩) i =
          .inr (C.tape (i - (x.length + 2)),
            if i - (x.length + 2) = wm.apply C.workHead then some q' else none) := by
        rw [letter, if_neg hin]
        simp only [Machine.execute, Function.update_of_ne hh]
        congr
      rw [hl]
      congr 2
      cases wm <;> simp only [arrives, Move.apply, decide_eq_true_eq] <;>
        exact ite_some_congr _ (by
          (try simp only [Bool.false_eq_true, false_iff]); omega)

/-- The window of the rule of an action turns the word of a configuration into the first
`|x| + 2 + L` letters of the configuration after the action. -/
theorem window_cfg (a : Action M.Γ M.Q) (hC : Fits M x L C) :
    window (rule a) (cfg M x L C) =
      (List.range (x.length + 2 + L)).map (letter M x (M.execute x C a)) := by
  apply List.ext_getElem
  · simp [length_window, length_cfg]
  · intro i h₁ h₂
    have hi : i < x.length + 2 + L := by simpa using h₂
    rw [getElem_window, List.getElem_map, List.getElem_range]
    have hu : (cfg M x L C)[i]'(by rw [length_cfg]; exact hi) = letter M x C i := by
      simp [cfg]
    rw [hu]
    exact rule_letter a hC i hi

/-- The word after an action is the word of the configuration after the action, with one
more work cell if the work head has left the last one. -/
theorem next_cfg (a : Action M.Γ M.Q) (hC : Fits M x L C) :
    next a (cfg M x L C) =
      cfg M x (if a.workMove = .right ∧ C.workHead + 1 = L then L + 1 else L)
        (M.execute x C a) := by
  have hL : 0 < L := lt_of_le_of_lt (Nat.zero_le _) hC.2.1
  have hlast : (cfg M x L C).reverse.head? = some (letter M x C (x.length + 2 + L - 1)) := by
    rw [List.head?_reverse, List.getLast?_eq_getElem?, length_cfg, getElem?_cfg,
      if_pos (by omega)]
  have hhead : headWk (some (letter M x C (x.length + 2 + L - 1))) =
      decide (C.workHead + 1 = L) := by
    rw [headWk_letter]
    exact decide_eq_decide.mpr (by omega)
  rw [next, window_cfg a hC, hlast, extraOf, hhead]
  by_cases h : a.workMove = .right ∧ C.workHead + 1 = L
  · rw [if_pos (by simpa using h), if_pos h, cfg, show x.length + 2 + (L + 1) =
      (x.length + 2 + L) + 1 by omega, List.range_succ, List.map_append]
    congr 1
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
    have hw : (M.execute x C a).workHead = L := by
      simp [Machine.execute, h.1, Move.apply, h.2]
    rw [letter, if_neg (by omega), show x.length + 2 + L - (x.length + 2) = L by omega,
      if_pos hw.symm]
    simp [Machine.execute, Function.update_of_ne (show L ≠ C.workHead by omega), hC.2.2 L le_rfl]
  · rw [if_neg (by simpa using h), if_neg h, List.append_nil, cfg]

/-- A configuration after an action fits into the word with one more work cell if the work
head has left the last one. -/
theorem fits_execute (a : Action M.Γ M.Q) (hC : Fits M x L C) :
    Fits M x (if a.workMove = .right ∧ C.workHead + 1 = L then L + 1 else L)
      (M.execute x C a) := by
  obtain ⟨hih, hwh, hbl⟩ := hC
  obtain ⟨q', w', im, wm⟩ := a
  refine ⟨by simp [Machine.execute], ?_, fun j hj => ?_⟩
  · cases wm <;> simp [Machine.execute, Move.apply] <;> (try split_ifs) <;> omega
  · have hj' : L ≤ j := by split_ifs at hj <;> omega
    simp [Machine.execute, Function.update_of_ne (show j ≠ C.workHead by omega), hbl j hj']

/-- The initial configuration fits into the word with one work cell. -/
theorem fits_initial (x : Word) : Fits M x 1 M.initial :=
  ⟨by simp [Machine.initial], by simp [Machine.initial], fun _ _ => rfl⟩

/-- If `g` has the value `v` at `k < N` and no value at any other number, then its values on
the numbers below `N` form the list `[v]`. -/
theorem filterMap_range_eq_singleton {β : Type} (g : ℕ → Option β) {N k : ℕ} {v : β}
    (hk : k < N) (hv : g k = some v) (hne : ∀ j, j ≠ k → g j = none) :
    (List.range N).filterMap g = [v] := by
  induction N with
  | zero => omega
  | succ N ih =>
    rw [List.range_succ, List.filterMap_append]
    by_cases h : k < N
    · rw [ih h]
      simp [hne N (by omega)]
    · have hkN : k = N := by omega
      subst hkN
      rw [List.filterMap_eq_nil_iff.mpr (fun j hj => hne j (by simp at hj; omega))]
      simp [hv]

end Lemmas

/-- The cell of the input under the input head, if a letter carries its mark. -/
def inputOf : Letter M → Option InputSymbol
  | .inl (s, true) => some s
  | _ => none

/-- The symbol under the work head and the state, if a letter carries the state. -/
def headOf : Letter M → Option (M.Γ × M.Q)
  | .inr (g, some q) => some (g, q)
  | _ => none

/-- What the machine observes in the word of a configuration: the symbol under the input
head, the symbol under the work head, and the state. -/
def obs (u : List (Letter M)) : Option InputSymbol × Option (M.Γ × M.Q) :=
  ((u.filterMap inputOf).head?, (u.filterMap headOf).head?)

/-- The observation in the word of a configuration is what the machine observes in it. -/
theorem obs_cfg {x : Word} {L : ℕ} {C : M.Config} (hC : Fits M x L C) :
    obs (cfg M x L C) =
      (some (readInput x C.inputHead), some (C.tape C.workHead, C.state)) := by
  obtain ⟨hih, hwh, -⟩ := hC
  have h₁ : (cfg M x L C).filterMap inputOf = [readInput x C.inputHead] := by
    rw [cfg, List.filterMap_map]
    refine filterMap_range_eq_singleton _ (k := C.inputHead) (by omega) ?_ fun j hj => ?_
    · simp [letter, inputOf, show C.inputHead < x.length + 2 by omega]
    · simp only [Function.comp_apply, letter]
      split_ifs <;> simp_all [inputOf]
  have h₂ : (cfg M x L C).filterMap headOf = [(C.tape C.workHead, C.state)] := by
    rw [cfg, List.filterMap_map]
    refine filterMap_range_eq_singleton _ (k := x.length + 2 + C.workHead) (by omega) ?_
      fun j hj => ?_
    · simp [letter, headOf]
    · simp only [Function.comp_apply, letter]
      split_ifs with h h' <;> simp [headOf]
      omega
  simp [obs, h₁, h₂]

/-- The actions possible after an observation. -/
def act : Option InputSymbol × Option (M.Γ × M.Q) → Finset (Action M.Γ M.Q)
  | (some i, some (g, q)) => M.transition q i g
  | _ => ∅

/-- An observation after which no action is possible, in an accepting state. -/
def final : Option InputSymbol × Option (M.Γ × M.Q) → Bool
  | (some i, some (g, q)) => decide ((M.transition q i g).card = 0) && M.accept q
  | _ => false

/-- The word of the initial configuration with one work cell. -/
def start (x : Word) : List (Letter M) :=
  .inl (.leftEnd, true) :: (x.map (fun b => .inl (.bit b, false)) ++
    [.inl (.rightEnd, false), .inr (M.blank, some M.start)])

/-- The start word is the word of the initial configuration with one work cell. -/
theorem start_eq (x : Word) : start x = cfg M x 1 M.initial := by
  apply List.ext_getElem
  · simp [start, length_cfg]
  · intro i h₁ h₂
    simp only [cfg, List.getElem_map, List.getElem_range]
    rcases i with _ | i
    · simp [start, letter, readInput, Machine.initial]
    · simp only [start, List.getElem_cons_succ]
      by_cases hi : i < x.length
      · rw [List.getElem_append_left (by simpa using hi)]
        simp [letter, readInput, Machine.initial, hi]
        omega
      · rw [List.getElem_append_right (by simpa using hi)]
        have hlen : i < x.length + 2 := by simp [start] at h₁; omega
        by_cases hi' : i = x.length
        · subst hi'
          simp [letter, readInput, Machine.initial]
        · have : i = x.length + 1 := by omega
          subst this
          simp [letter, Machine.initial]

end Configurations

/-- There are letters. -/
local instance {M : Machine} : Nonempty (Letter M) := ⟨.inl (.leftEnd, false)⟩

/-! ### The tests of the walk -/

section Tests

variable {M : Machine} [DecidableEq M.Γ] [DecidableEq M.Q]

variable (M) in
/-- The step test: the second word codes the word of a configuration after an action that is
possible in the configuration coded by the first word. -/
def stepTest (c d : Word) : Bool :=
  (Finset.univ : Finset (Option InputSymbol × Option (M.Γ × M.Q))).toList.any fun o =>
    decide (obs (dec c : List (Letter M)) = o) &&
      (act o).toList.any fun a => decide (enc (next a (dec c : List (Letter M))) = d)

/-- The step test accepts exactly the pairs of a word and the code of the word after an
action possible in its observation. -/
theorem stepTest_iff (c d : Word) :
    stepTest M c d = true ↔ ∃ a ∈ act (obs (dec c : List (Letter M))),
      enc (next a (dec c : List (Letter M))) = d := by
  simp [stepTest, List.any_eq_true]

/-- A finite disjunction of tests is a test. -/
theorem polyTime_any_list {ι : Type} (l : List ι) (t : ι → Word → Bool)
    (h : ∀ i ∈ l, PolyTime fun z => [t i z]) :
    PolyTime fun z => [l.any fun i => t i z] := by
  induction l with
  | nil => simpa using polyTime_const (Γ := Bool) [false]
  | cons i l ih =>
    simpa using polyTime_test_or (h i (by simp)) (ih fun j hj => h j (by simp [hj]))

omit [DecidableEq M.Γ] [DecidableEq M.Q] in
/-- The observation is computable in polynomial time. -/
theorem polyTime_obs : PolyTime fun u : List (Letter M) => [obs u] := by
  have h₁ : PolyTime fun u : List (Letter M) => [(u.filterMap inputOf).head?] :=
    polyTime_comp (polyTime_filterMap inputOf) (polyTime_ofHead fun o => [o])
  have h₂ : PolyTime fun u : List (Letter M) => [(u.filterMap headOf).head?] :=
    polyTime_comp (polyTime_filterMap headOf) (polyTime_ofHead fun o => [o])
  exact polyTime_of_eq (polyTime_zipWith Prod.mk h₁ h₂) fun u => by simp [obs]

omit [DecidableEq M.Γ] [DecidableEq M.Q] in
/-- The word after an action is computable in polynomial time. -/
theorem polyTime_next (a : Action M.Γ M.Q) : PolyTime (next a : List (Letter M) → _) :=
  polyTime_append (polyTime_window _)
    (polyTime_comp polyTime_reverse (polyTime_ofHead (extraOf a)))

/-- The step test, applied to the words of a pair inside a pair, is computable in polynomial
time. -/
theorem polyTime_stepTest :
    PolyTime fun z => [stepTest M (pairFst (pairSnd z)) (pairSnd (pairSnd z))] := by
  have hd : PolyTime (dec : Word → List (Letter M)) := polyTime_dec
  have hdec : PolyTime fun z => (dec (pairFst (pairSnd z)) : List (Letter M)) :=
    polyTime_of_eq (polyTime_comp (polyTime_pairFst_comp polyTime_pairSnd) hd) fun z => rfl
  refine polyTime_any_list _ _ fun o _ => polyTime_test_and ?_ ?_
  · exact polyTime_of_eq (polyTime_decide_eq (polyTime_comp hdec polyTime_obs)
      (polyTime_const [o])) fun z => by simp
  · refine polyTime_any_list _ _ fun a _ => ?_
    exact polyTime_decide_eq (polyTime_comp (polyTime_comp hdec (polyTime_next a)) polyTime_enc)
      (polyTime_pairSnd_comp polyTime_pairSnd)

omit [DecidableEq M.Γ] [DecidableEq M.Q] in
variable (M) in
/-- The start test: the word codes the initial configuration with one work cell. -/
def startTest (z : Word) : Bool := decide (pairSnd z = enc (start (M := M) (pairFst z)))

omit [DecidableEq M.Γ] [DecidableEq M.Q] in
/-- The start test is computable in polynomial time. -/
theorem polyTime_startTest : PolyTime fun z => [startTest M z] := by
  have hs : PolyTime (start (M := M)) :=
    polyTime_of_eq (polyTime_cons _ (polyTime_append_const (polyTime_map _) _)) fun x => rfl
  have he : PolyTime (enc : List (Letter M) → Word) := polyTime_enc
  have hse : PolyTime fun z => enc (start (M := M) (pairFst z)) :=
    polyTime_of_eq (polyTime_comp (polyTime_comp polyTime_pairFst hs) he) fun z => rfl
  exact polyTime_decide_eq polyTime_pairSnd hse

omit [DecidableEq M.Γ] [DecidableEq M.Q] in
variable (M) in
/-- The final test: the word codes an accepting configuration without successors. -/
def finalTest (z : Word) : Bool := final (obs (dec (pairSnd z) : List (Letter M)))

omit [DecidableEq M.Γ] [DecidableEq M.Q] in
/-- The final test is computable in polynomial time. -/
theorem polyTime_finalTest : PolyTime fun z => [finalTest M z] :=
  polyTime_of_eq (polyTime_comp (polyTime_comp (polyTime_comp polyTime_pairSnd polyTime_dec)
    polyTime_obs) (polyTime_map final)) fun _ => rfl

end Tests

/-! ### Walks and runs -/

section Walks

variable {M : Machine} [DecidableEq M.Γ] [DecidableEq M.Q] {x : Word}

omit [DecidableEq M.Γ] [DecidableEq M.Q] in
/-- The final test accepts the word of a configuration exactly if the configuration is
terminal and its state accepting. -/
theorem final_cfg {L : ℕ} {C : M.Config} (hC : Fits M x L C) :
    final (obs (cfg M x L C)) = true ↔ M.Terminal x C ∧ M.accept C.state = true := by
  rw [obs_cfg hC, Lax238815Proofs.TimeToTiling.terminal_iff]
  simp [final, Finset.card_eq_zero]

/-- The step test accepts the codes of a configuration and of the configuration after a
possible action. -/
theorem stepTest_cfg {L : ℕ} {C : M.Config} (hC : Fits M x L C) {a : Action M.Γ M.Q}
    (ha : a ∈ M.transition C.state (readInput x C.inputHead) (C.tape C.workHead)) :
    stepTest M (enc (cfg M x L C))
      (enc (cfg M x (if a.workMove = .right ∧ C.workHead + 1 = L then L + 1 else L)
        (M.execute x C a))) = true := by
  rw [stepTest_iff, dec_enc, obs_cfg hC]
  exact ⟨a, ha, by rw [next_cfg a hC]⟩

/-- Every run gives a walk of the step test from the word of the initial configuration to a
word of the configuration reached, through words of at most `|Letter M| (|x| + 2 + s)` bits if
the machine uses at most `s` work cells on `x`. -/
theorem walk_of_run {s : ℕ} (hsp : M.UsesSpace x s) {n : ℕ}
    {C : M.Config} (h : M.Run x n C) :
    ∃ L, Fits M x L C ∧ L ≤ s ∧ ∃ ds : List Word,
      (enc (start (M := M) x) :: ds).IsChain (fun c d => stepTest M c d = true) ∧
      (enc (start (M := M) x) :: ds).getLast (List.cons_ne_nil _ _) = enc (cfg M x L C) ∧
      ∀ c ∈ enc (start (M := M) x) :: ds,
        c.length ≤ Fintype.card (Letter M) * (x.length + 2 + s) := by
  induction h with
  | zero =>
    have h1 : 1 ≤ s := hsp 0 _ .zero
    refine ⟨1, fits_initial x, h1, [], List.isChain_singleton _, by simp [start_eq], ?_⟩
    intro c hc
    rw [List.mem_singleton] at hc
    subst hc
    rw [length_enc, start_eq, length_cfg]
    exact Nat.mul_le_mul_left _ (by omega)
  | @succ m c d hr hst ih =>
    obtain ⟨L, hF, hLs, ds, hch, hlast, hlen⟩ := ih
    obtain ⟨a, ha, rfl⟩ := hst
    have hL' : (if a.workMove = .right ∧ c.workHead + 1 = L then L + 1 else L) ≤ s := by
      have hs := hsp (m + 1) _ (.succ hr ⟨a, ha, rfl⟩)
      split_ifs with h
      · have hw : (M.execute x c a).workHead = L := by
          simp [Machine.execute, h.1, Move.apply, h.2]
        omega
      · exact hLs
    refine ⟨_, fits_execute a hF, hL', ds ++ [enc (cfg M x
      (if a.workMove = .right ∧ c.workHead + 1 = L then L + 1 else L) (M.execute x c a))],
      ?_, ?_, ?_⟩
    · rw [← List.cons_append]
      refine hch.append (List.isChain_singleton _) fun u hu v hv => ?_
      rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _), hlast, Option.mem_some_iff] at hu
      simp only [List.head?_cons, Option.mem_some_iff] at hv
      rw [← hu, ← hv]
      exact stepTest_cfg hF ha
    · simp
    · intro u hu
      rw [← List.cons_append, List.mem_append] at hu
      rcases hu with hu | hu
      · exact hlen u hu
      · rw [List.mem_singleton] at hu
        subst hu
        rw [length_enc, length_cfg]
        exact Nat.mul_le_mul_left _ (by omega)

/-- Every walk of the step test from the word of a reachable configuration to a word that
passes the final test gives an accepting run. -/
theorem accepts_of_walk (ds : List Word) {n L : ℕ} {C : M.Config} (hr : M.Run x n C)
    (hC : Fits M x L C)
    (hch : (enc (cfg M x L C) :: ds).IsChain (fun c d => stepTest M c d = true))
    (hfin : final (obs (dec ((enc (cfg M x L C) :: ds).getLast (List.cons_ne_nil _ _)) :
      List (Letter M))) = true) : M.Accepts x := by
  induction ds generalizing n L C with
  | nil =>
    rw [List.getLast_singleton, dec_enc, final_cfg hC] at hfin
    exact ⟨n, C, hr, hfin⟩
  | cons d ds ih =>
    rw [List.isChain_cons_cons] at hch
    obtain ⟨hstep, hch⟩ := hch
    rw [stepTest_iff, dec_enc, obs_cfg hC] at hstep
    obtain ⟨a, ha, rfl⟩ := hstep
    rw [next_cfg a hC] at hch hfin
    rw [List.getLast_cons (List.cons_ne_nil _ _)] at hfin
    exact ih (.succ hr ⟨a, ha, rfl⟩) (fits_execute a hC) hch hfin

end Walks

/-! ### Closure under polynomial-time reductions -/

/-- A product with a sum and a power of two is at most a power of two. -/
theorem mul_add_two_pow_le (k a c : ℕ) : k * (a + 2 ^ c) ≤ 2 ^ (k + a + c) := by
  have hk : k ≤ 2 ^ k := (Nat.lt_two_pow_self).le
  have ha : a + 1 ≤ 2 ^ a := Nat.lt_two_pow_self
  have hc : 1 ≤ 2 ^ c := Nat.one_le_two_pow
  have h₁ : a + 2 ^ c ≤ 2 ^ a * 2 ^ c := by nlinarith
  calc k * (a + 2 ^ c) ≤ 2 ^ k * (2 ^ a * 2 ^ c) := Nat.mul_le_mul hk h₁
    _ = 2 ^ (k + a + c) := by rw [pow_add, pow_add, mul_assoc]

/-- The preimage of a language in `NExpSpace` under a function computable in polynomial time
is in `NExpSpace`. -/
theorem mem_NEXPSPACE_preimage {g : Word → Word} (hg : PolyTime g) {B : Language}
    (hB : B ∈ NEXPSPACE) : g ⁻¹' B ∈ NEXPSPACE := by
  classical
  obtain ⟨p, M, hdec, hsp⟩ := hB
  obtain ⟨P, hP⟩ := polyTime_length_le hg
  have h := nexpspace_of_walk_comp
    (Polynomial.C (Fintype.card (Letter M)) + P + Polynomial.C 2 + p.comp P) g hg
    (startTest M) (fun z => stepTest M (pairFst (pairSnd z)) (pairSnd (pairSnd z)))
    (finalTest M) polyTime_startTest polyTime_stepTest polyTime_finalTest
  convert h using 1
  ext w
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, startTest, finalTest, pairFst_pair,
    pairSnd_pair]
  rw [← (hdec (g w)).2]
  have hbound : Fintype.card (Letter M) * ((g w).length + 2 + 2 ^ p.eval (g w).length) ≤
      2 ^ (Polynomial.C (Fintype.card (Letter M)) + P + Polynomial.C 2 + p.comp P).eval
        w.length := by
    have h₁ := mul_add_two_pow_le (Fintype.card (Letter M)) ((g w).length + 2)
      (p.eval (g w).length)
    have h₂ : p.eval (g w).length ≤ p.eval (P.eval w.length) :=
      Lax434930Proofs.PolynomialComposition.eval_mono p (hP w)
    have h₃ := hP w
    simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_comp]
    refine h₁.trans (Nat.pow_le_pow_right (by norm_num) ?_)
    omega
  constructor
  · rintro ⟨n, C, hr, hfin⟩
    obtain ⟨L, hC, -, ds, hch, hlast, hlen⟩ :=
      walk_of_run (hsp (g w)) hr
    refine ⟨_ :: ds, List.cons_ne_nil _ _, fun c hc => (hlen c hc).trans hbound, by simp, hch,
      ?_⟩
    rw [hlast, dec_enc]
    exact (final_cfg hC).2 hfin
  · rintro ⟨cs, hne, -, hI, hch, hfin⟩
    cases cs with
    | nil => exact absurd rfl hne
    | cons c ds =>
      simp only [List.head_cons] at hI
      have hc := of_decide_eq_true hI
      subst hc
      simp only [start_eq] at hch hfin
      exact accepts_of_walk ds .zero (fits_initial _) hch hfin

/-- `ExpSpace` is contained in `NExpSpace`: a deterministic machine is a machine. -/
theorem expspace_subset_nexpspace : EXPSPACE ⊆ NEXPSPACE := by
  rintro A ⟨p, M, -, hdec, hsp⟩
  exact ⟨p, M, hdec, hsp⟩

/-- The preimage of a language in `ExpSpace` under a function computable in polynomial time
is in `ExpSpace`. -/
theorem mem_EXPSPACE_preimage {g : Word → Word} (hg : PolyTime g) {B : Language}
    (hB : B ∈ EXPSPACE) : g ⁻¹' B ∈ EXPSPACE :=
  NondeterministicSpace (mem_NEXPSPACE_preimage hg (expspace_subset_nexpspace hB))

/-- `NExpSpace` is closed under polynomial-time reductions. -/
theorem mem_NEXPSPACE_of_reduces {A B : Language} (h : Reduces A B) (hB : B ∈ NEXPSPACE) :
    A ∈ NEXPSPACE := by
  obtain ⟨g, hg, hAB⟩ := h
  have hA : A = g ⁻¹' B := Set.ext hAB
  exact hA ▸ mem_NEXPSPACE_preimage hg hB

/-- `ExpSpace` is closed under polynomial-time reductions. -/
theorem mem_EXPSPACE_of_reduces {A B : Language} (h : Reduces A B) (hB : B ∈ EXPSPACE) :
    A ∈ EXPSPACE := by
  obtain ⟨g, hg, hAB⟩ := h
  have hA : A = g ⁻¹' B := Set.ext hAB
  exact hA ▸ mem_EXPSPACE_preimage hg hB

end

end Lax238815Proofs.ExpspaceClosure
