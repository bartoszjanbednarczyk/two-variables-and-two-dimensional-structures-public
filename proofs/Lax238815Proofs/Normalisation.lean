import Mathlib.Tactic
import Lax238815.Normalisation

set_option linter.unusedVariables.analyzeTactics true

/-!
# Normalising the machine

The three statements of the passage of Appendix B on the normalised machine. The paper states
them without proof. The first is the assumption made without loss of generality, for which
the paper refers to Kieroński (pp. 1671–1672): every machine working in time `2 ^ (n ^ k)` has
a normalised machine with the same accepted inputs whose running time is larger by a constant
factor only. The paper introduces the second by "Hence" and the third by "Thus".
Not in the paper: the normalised machine folds the two halves of the tape into one, marks
cell `0`, and offers the transitions of the machine one by one, so that every non-halting
state has exactly two transitions.
The evident argument: for the second statement, the constant factor is absorbed by a constant
`r` added to the exponent; for the third, a non-halting configuration of a normalised machine
has a successor, so a configuration reached after `2 ^ N - 1` steps is halting, and the head
starts on cell `0`, never moves left of it, and moves by one cell in every step.
-/

namespace Lax238815Proofs

open Lax238815.Machines

/-! ### The normalised machine

The normalised machine keeps the two halves of the tape of `M` in one half: its cell `p` holds
the cells `p` and `-p - 1` of `M`. Cell `0` carries a mark, so that the machine never moves
left of it; where `M` crosses between its cells `-1` and `0`, the machine steps to the right
and back. The cells to the right of those visited so far still hold the input. The rightmost
prepared cell carries a mark, and a cell entered from it is prepared first: its lower letter
becomes blank. So the machine does not depend on the lower letters and marks of its input, and
on every word it follows `M` on the word of the upper letters.

The transitions of `M` are offered one by one, in a fixed order. At the simulated head the
machine either performs the offered transition, if `M` can apply it, or steps to the right and
back and offers the next one; behind the last transition it halts, accepting if the state of
`M` is universal and rejecting otherwise. Where it has no choice, its two transitions differ
in a spare bit of the state only. Every step of `M` takes at most `2 * |cands| + 3` steps.
-/

/-- All transitions of `M`, in a fixed order: the order in which the normalised machine
offers them. -/
noncomputable def Normalisation.cands (M : ATM) : List M.Transition :=
  (Finset.univ : Finset (M.State × M.Letter × Bool)).toList.map
    fun t => (t.1, t.2.1, if t.2.2 then Dir.right else Dir.left)

/-- The letters of the normalised machine. A cell of its tape holds two cells of the tape of
`M`, the cell at the same position (the upper letter) and the mirrored cell left of cell `0`
(the lower letter), a mark for cell `0`, and a mark for the rightmost cell that the simulation
has prepared. -/
abbrev Normalisation.L (M : ATM) : Type := M.Letter × M.Letter × Bool × Bool

/-- The positions in the list of transitions, and the position behind its end. -/
abbrev Normalisation.Idx (M : ATM) : Type := Fin ((Normalisation.cands M).length + 1)

/-- The states of the normalised machine: the initial state; the states at the simulated head,
with the state of `M`, the side of the tape (upper or lower), the position of the transition
offered next, and a spare bit; the states one cell to the right of the simulated head, with
the same data; the states on a cell that is to be prepared; and the two final states. -/
abbrev Normalisation.St (M : ATM) : Type :=
  Unit ⊕ (M.State × Bool × Normalisation.Idx M × Bool) ⊕
    (M.State × Bool × Normalisation.Idx M × Bool) ⊕ (M.State × Bool × Bool) ⊕ Bool

namespace Normalisation

variable {M : ATM}

/-- The initial state. -/
@[match_pattern] abbrev sInit : St M := .inl ()

/-- The state at the simulated head. -/
@[match_pattern] abbrev sHome (q : M.State) (sd : Bool) (i : Idx M) (b : Bool) : St M :=
  .inr (.inl (q, sd, i, b))

/-- The state one cell to the right of the simulated head. -/
@[match_pattern] abbrev sAway (q : M.State) (sd : Bool) (i : Idx M) (b : Bool) : St M :=
  .inr (.inr (.inl (q, sd, i, b)))

/-- The state on a cell that is to be prepared. -/
@[match_pattern] abbrev sCook (q : M.State) (sd : Bool) (b : Bool) : St M :=
  .inr (.inr (.inr (.inl (q, sd, b))))

/-- The final states: accepting for `true`, rejecting for `false`. -/
@[match_pattern] abbrev sFin (a : Bool) : St M := .inr (.inr (.inr (.inr a)))

/-- The cell of `M` that the cell `p` of the normalised machine holds on the given side. -/
def pos (sd : Bool) (p : ℤ) : ℤ := if sd then p else -p - 1

/-- The letter of `M` on the given side of a letter. -/
def sel (sd : Bool) (x : L M) : M.Letter := if sd then x.1 else x.2.1

/-- Writing a letter of `M` on the given side of a letter. -/
def wr (sd : Bool) (x : L M) (a : M.Letter) : L M :=
  if sd then (a, x.2.1, x.2.2.1, x.2.2.2) else (x.1, a, x.2.2.1, x.2.2.2)

/-- The letter of a newly prepared cell: the lower letter is blank, and the cell is the
rightmost prepared one. -/
def cookL (x : L M) (z : Bool) : L M := (x.1, M.blank, z, true)

/-- A letter without the mark of the rightmost prepared cell. -/
def clearF (x : L M) : L M := (x.1, x.2.1, x.2.2.1, false)

/-- Whether the normalised machine moves right when `M` moves in the given direction. -/
def movesRight (sd : Bool) : Dir → Bool
  | .right => sd
  | .left => !sd

/-- Whether a kind of states is the universal one. -/
def isUniv : StateKind → Bool
  | .universal => true
  | _ => false

/-- The position after `i`, or `i` itself at the end of the list. -/
noncomputable def nx (i : Idx M) : Idx M :=
  ⟨min (i.val + 1) (cands M).length, Nat.lt_succ_of_le (min_le_right _ _)⟩

/-- The transition of the normalised machine that performs the transition `t` of `M` on the
side `sd` of the scanned letter `x`. -/
noncomputable def take (sd : Bool) (x : L M) (t : M.Transition) : St M × L M × Dir :=
  if movesRight sd t.2.2 then
    (if x.2.2.2 then sCook t.1 sd false else sHome t.1 sd 0 false, clearF (wr sd x t.2.1),
      .right)
  else if x.2.2.1 then (sAway t.1 (!sd) 0 false, wr sd x t.2.1, .right)
  else (sHome t.1 sd 0 false, wr sd x t.2.1, .left)

open Classical in
/-- The two transitions of the normalised machine in a state reading a letter. -/
noncomputable def trans : St M → L M → (St M × L M × Dir) × (St M × L M × Dir)
  | .inl (), x =>
      ((sAway M.init true 0 false, cookL x true, .right),
        (sAway M.init true 0 true, cookL x true, .right))
  | .inr (.inl (q, sd, i, _)), x =>
      match (cands M)[i.val]? with
      | none =>
          ((sFin (isUniv (M.kind q)), (M.blank, M.blank, false, false), .right),
            (sFin (isUniv (M.kind q)), (M.blank, M.blank, false, true), .right))
      | some t =>
          (if t ∈ M.δ q (sel sd x) ∧ M.kind q ≠ .rejecting then take sd x t
            else (sAway q sd (nx i) true, x, .right),
            (sAway q sd (nx i) false, x, .right))
  | .inr (.inr (.inl (q, sd, i, _))), x =>
      ((sHome q sd i false, x, .left), (sHome q sd i true, x, .left))
  | .inr (.inr (.inr (.inl (q, sd, _)))), x =>
      ((sAway q sd 0 false, cookL x false, .right), (sAway q sd 0 true, cookL x false, .right))
  | .inr (.inr (.inr (.inr _))), x => ((sFin true, x, .right), (sFin false, x, .right))

/-- The kinds of the states of the normalised machine. -/
def kindT : St M → StateKind
  | .inl () => .existential
  | .inr (.inl (q, _, _, _)) =>
      match M.kind q with
      | .rejecting => .existential
      | k => k
  | .inr (.inr (.inl _)) => .existential
  | .inr (.inr (.inr (.inl _))) => .existential
  | .inr (.inr (.inr (.inr a))) => if a then .accepting else .rejecting

variable (M)

/-- The numbering of the states. -/
noncomputable def eS : St M ≃ Fin (Fintype.card (St M)) := Fintype.equivFin _

/-- The numbering of the letters. -/
noncomputable def eL : L M ≃ Fin (Fintype.card (L M)) := Fintype.equivFin _

/-- The normalised machine. -/
noncomputable def norm : ATM where
  numStates := Fintype.card (St M)
  numLetters := Fintype.card (L M)
  kind q := kindT ((eS M).symm q)
  init := eS M sInit
  blank := eL M (M.blank, M.blank, false, false)
  δ q a :=
    {((eS M (trans ((eS M).symm q) ((eL M).symm a)).1.1,
        eL M (trans ((eS M).symm q) ((eL M).symm a)).1.2.1,
        (trans ((eS M).symm q) ((eL M).symm a)).1.2.2) : Fin _ × Fin _ × Dir),
      (eS M (trans ((eS M).symm q) ((eL M).symm a)).2.1,
        eL M (trans ((eS M).symm q) ((eL M).symm a)).2.2.1,
        (trans ((eS M).symm q) ((eL M).symm a)).2.2.2)}

/-- The numbering of the states, onto the states of the normalised machine. -/
noncomputable def encS : St M ≃ (norm M).State := eS M

/-- The numbering of the letters, onto the letters of the normalised machine. -/
noncomputable def encL : L M ≃ (norm M).Letter := eL M

variable {M}

/-- The unnumbered state of a configuration. -/
noncomputable def st (κ : (norm M).Config) : St M := (encS M).symm κ.state

/-- The unnumbered tape of a configuration. -/
noncomputable def rd (κ : (norm M).Config) (p : ℤ) : L M := (encL M).symm (κ.tape p)

/-- The numbered form of a transition. -/
noncomputable def mk (t : St M × L M × Dir) : (norm M).Transition :=
  (encS M t.1, encL M t.2.1, t.2.2)

/-- The state after a transition is the state of the transition. -/
@[simp] theorem st_apply (κ : (norm M).Config) (t : St M × L M × Dir) :
    st (κ.apply (mk t)) = t.1 := by
  simp [st, mk, ATM.Config.apply]

/-- A transition changes the tape only under the head, where it writes its letter. -/
@[simp] theorem rd_apply (κ : (norm M).Config) (t : St M × L M × Dir) :
    rd (κ.apply (mk t)) = Function.update (rd κ) κ.head t.2.1 := by
  funext p
  simp only [rd, mk, ATM.Config.apply, Function.update_apply]
  split_ifs <;> simp

/-- A transition to the right moves the head one cell to the right. -/
@[simp] theorem head_apply_right (κ : (norm M).Config) (s : St M) (x : L M) :
    (κ.apply (mk (s, x, Dir.right))).head = κ.head + 1 := rfl

/-- A transition to the left moves the head one cell to the left. -/
@[simp] theorem head_apply_left (κ : (norm M).Config) (s : St M) (x : L M) :
    (κ.apply (mk (s, x, Dir.left))).head = κ.head - 1 := rfl

/-- The kind of the state of a configuration is the kind of its unnumbered state. -/
theorem kind_eq (κ : (norm M).Config) : (norm M).kind κ.state = kindT (st κ) := rfl

/-- Distinct transitions have distinct numbered forms. -/
theorem mk_injective : Function.Injective (mk (M := M)) := by
  rintro ⟨s, x, d⟩ ⟨s', x', d'⟩ h
  simp only [mk, Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at h
  obtain ⟨h1, h2, h3⟩ := h
  rw [h1, h2, h3]

/-- The steps of the normalised machine: one of the two transitions of the state and the
scanned letter is applied. -/
theorem step_iff {κ κ' : (norm M).Config} :
    (norm M).Step κ κ' ↔ ¬ (norm M).Halting κ.state ∧
      (κ' = κ.apply (mk (trans (st κ) (rd κ κ.head)).1) ∨
        κ' = κ.apply (mk (trans (st κ) (rd κ κ.head)).2)) := by
  constructor
  · rintro ⟨hh, t, ht, rfl⟩
    refine ⟨hh, ?_⟩
    rcases ht with rfl | rfl
    · exact .inl rfl
    · exact .inr rfl
  · rintro ⟨hh, rfl | rfl⟩
    · exact ⟨hh, _, Set.mem_insert _ _, rfl⟩
    · exact ⟨hh, _, Set.mem_insert_of_mem _ rfl, rfl⟩

/-- Every transition of `M` occurs in the list of transitions. -/
theorem mem_cands (t : M.Transition) : ∃ j : ℕ, (cands M)[j]? = some t := by
  apply List.getElem?_of_mem
  obtain ⟨q, a, d⟩ := t
  refine List.mem_map.mpr ⟨(q, a, match d with | .right => true | .left => false),
    Finset.mem_toList.mpr (Finset.mem_univ _), ?_⟩
  cases d <;> rfl

/-! ### The tape of the normalised machine -/

/-- The tape `T` of the normalised machine, prepared up to cell `m`, holds the tape of `M`:
a prepared cell `p` holds the cells `p` and `-p - 1` of `M` and the two marks, an unprepared
cell `p` holds the cell `p` of `M` as its upper letter, and the cell `-p - 1` of `M` is then
blank. -/
def Rep (T : ℤ → L M) (m : ℤ) (tape : ℤ → M.Letter) : Prop :=
  ∀ p : ℤ, 0 ≤ p →
    (p ≤ m → T p = (tape p, tape (-p - 1), decide (p = 0), decide (p = m))) ∧
    (m < p → tape p = (T p).1 ∧ tape (-p - 1) = M.blank)

/-- Writing on one side of a prepared cell. -/
theorem Rep.write {T : ℤ → L M} {m : ℤ} {tape : ℤ → M.Letter} (h : Rep T m tape) (sd : Bool)
    {p : ℤ} (hp : 0 ≤ p) (hpm : p ≤ m) (a : M.Letter) :
    Rep (Function.update T p (wr sd (T p) a)) m (Function.update tape (pos sd p) a) := by
  intro q hq
  have hT := (h p hp).1 hpm
  have hq' := h q hq
  by_cases hqp : q = p
  · subst hqp
    refine ⟨fun _ => ?_, fun hlt => absurd hlt (by omega)⟩
    rw [Function.update_self, hT]
    have e1 : (-q - 1 : ℤ) ≠ q := by omega
    cases sd <;> simp [wr, pos, e1, e1.symm]
  · rw [Function.update_of_ne hqp]
    have h1 : Function.update tape (pos sd p) a q = tape q :=
      Function.update_of_ne (by cases sd <;> simp [pos] <;> omega) _ _
    have h2 : Function.update tape (pos sd p) a (-q - 1) = tape (-q - 1) :=
      Function.update_of_ne (by cases sd <;> simp [pos] <;> omega) _ _
    rw [h1, h2]
    exact hq'

/-- Preparing the next cell: the mark of the rightmost prepared cell moves one cell to the
right. -/
theorem Rep.extend {T T₂ : ℤ → L M} {m : ℤ} {tape : ℤ → M.Letter} (h : Rep T m tape)
    (hm : -1 ≤ m) (h₁ : ∀ p, 0 ≤ p → p ≠ m → p ≠ m + 1 → T₂ p = T p)
    (h₂ : 0 ≤ m → T₂ m = clearF (T m))
    (h₃ : T₂ (m + 1) = cookL (T (m + 1)) (decide (m + 1 = 0))) : Rep T₂ (m + 1) tape := by
  intro p hp
  have hp' := h p hp
  refine ⟨fun hle => ?_, fun hlt => ?_⟩
  · rcases lt_trichotomy p m with hlt | rfl | hgt
    · rw [h₁ p hp (by omega) (by omega), hp'.1 (by omega)]
      simp only [Prod.mk.injEq, true_and, decide_eq_decide]
      omega
    · rw [h₂ hp, hp'.1 le_rfl]
      simp [clearF]
    · obtain rfl : p = m + 1 := by omega
      obtain ⟨e1, e2⟩ := hp'.2 (by omega)
      rw [h₃, e1, e2]
      simp [cookL]
  · rw [h₁ p hp (by omega) (by omega)]
    exact hp'.2 (by omega)

/-! ### Configurations of the normalised machine that stand for configurations of `M` -/

/-- At the simulated head: the state of `M` is stored, the tape holds the tape of `M`, and the
head is on the prepared cell that holds the cell under the head of `M`. -/
def SimHome (κ : (norm M).Config) (c : M.Config) : Prop :=
  ∃ (sd : Bool) (i : Idx M) (b : Bool) (m : ℤ), st κ = sHome c.state sd i b ∧ 0 ≤ κ.head ∧
    κ.head ≤ m ∧ Rep (rd κ) m c.tape ∧ c.head = pos sd κ.head

/-- One cell to the right of the simulated head: the step back leads to the simulated head. -/
def SimAway (κ : (norm M).Config) (c : M.Config) : Prop :=
  ∃ (sd : Bool) (i : Idx M) (b : Bool), st κ = sAway c.state sd i b ∧
    ∀ b' : Bool, SimHome (κ.apply (mk (sHome c.state sd i b', rd κ κ.head, .left))) c

/-- On a cell to be prepared: preparing it leads one cell to the right of the simulated
head. -/
def SimCook (κ : (norm M).Config) (c : M.Config) : Prop :=
  ∃ (sd b : Bool), st κ = sCook c.state sd b ∧
    ∀ b' : Bool,
      SimAway (κ.apply (mk (sAway c.state sd 0 b', cookL (rd κ κ.head) false, .right))) c

/-- In the initial state: preparing cell `0` leads one cell to the right of the simulated
head. -/
def SimInit (κ : (norm M).Config) (c : M.Config) : Prop :=
  st κ = sInit ∧
    ∀ b' : Bool,
      SimAway (κ.apply (mk (sAway M.init true 0 b', cookL (rd κ κ.head) true, .right))) c

/-- The configuration `κ` of the normalised machine stands for the configuration `c` of
`M`. -/
def Sim (κ : (norm M).Config) (c : M.Config) : Prop :=
  SimHome κ c ∨ SimAway κ c ∨ SimCook κ c ∨ SimInit κ c

/-- The position of the transition that a state offers next. -/
def idx : St M → ℕ
  | .inr (.inl (_, _, i, _)) => i.val
  | .inr (.inr (.inl (_, _, i, _))) => i.val
  | _ => 0

/-- A bound on the number of steps that the normalised machine still makes before it
performs a transition of `M` or halts. -/
noncomputable def pot : St M → ℕ
  | .inl () => 2 * (cands M).length + 3
  | .inr (.inl (_, _, i, _)) => 2 * ((cands M).length - i.val) + 1
  | .inr (.inr (.inl (_, _, i, _))) => 2 * ((cands M).length - i.val) + 2
  | .inr (.inr (.inr (.inl _))) => 2 * (cands M).length + 3
  | .inr (.inr (.inr (.inr _))) => 0

/-- The bound is at most `2 * |cands| + 3`. -/
theorem pot_le (s : St M) : pot s ≤ 2 * (cands M).length + 3 := by
  rcases s with _ | ⟨_, _, i, _⟩ | ⟨_, _, i, _⟩ | _ | _ <;> simp only [pot] <;> omega

/-- A position is at most the length of the list of transitions. -/
theorem idx_le (s : St M) : idx s ≤ (cands M).length := by
  rcases s with _ | ⟨_, _, i, _⟩ | ⟨_, _, i, _⟩ | _ | _ <;> simp only [idx] <;> omega

/-- At the simulated head, the head is not left of cell `0`. -/
theorem simHome_head {κ : (norm M).Config} {c : M.Config} (h : SimHome κ c) : 0 ≤ κ.head := by
  obtain ⟨_, _, _, _, _, h0, _⟩ := h
  exact h0

/-- One cell to the right of the simulated head, the head is right of cell `0`. -/
theorem simAway_head {κ : (norm M).Config} {c : M.Config} (h : SimAway κ c) : 1 ≤ κ.head := by
  obtain ⟨sd, i, b, -, h⟩ := h
  have := simHome_head (h false)
  rw [head_apply_left] at this
  omega

/-- The head of a configuration that stands for a configuration of `M` is not left of
cell `0`. -/
theorem sim_head {κ : (norm M).Config} {c : M.Config} (h : Sim κ c) : 0 ≤ κ.head := by
  rcases h with h | h | ⟨sd, b, -, h⟩ | ⟨-, h⟩
  · exact simHome_head h
  · have := simAway_head h
    omega
  · have := simAway_head (h false)
    rw [head_apply_right] at this
    omega
  · have := simAway_head (h false)
    rw [head_apply_right] at this
    omega

/-- One cell to the right of a cell that holds the cell under the head of `M`. -/
theorem simAway_intro {κ : (norm M).Config} {c : M.Config} {sd : Bool} {i : Idx M} {b : Bool}
    {m : ℤ} (hst : st κ = sAway c.state sd i b) (hhead : 1 ≤ κ.head) (hm : κ.head - 1 ≤ m)
    (hrep : Rep (rd κ) m c.tape) (hpos : c.head = pos sd (κ.head - 1)) : SimAway κ c := by
  refine ⟨sd, i, b, hst, fun b' => ⟨sd, i, b', m, by simp, ?_, ?_, ?_, ?_⟩⟩
  · rw [head_apply_left]
    omega
  · rw [head_apply_left]
    exact hm
  · rw [rd_apply]
    simpa using hrep
  · rw [head_apply_left]
    exact hpos

/-- On the cell behind the rightmost prepared cell, whose mark has been removed. -/
theorem simCook_intro {κ : (norm M).Config} {c : M.Config} {sd b : Bool} {m : ℤ}
    {T : ℤ → L M} (hst : st κ = sCook c.state sd b) (hT : Rep T m c.tape) (hm0 : 0 ≤ m)
    (hhead : κ.head = m + 1) (h₁ : ∀ p, 0 ≤ p → p ≠ m → rd κ p = T p)
    (h₂ : rd κ m = clearF (T m)) (hpos : c.head = pos sd κ.head) : SimCook κ c := by
  refine ⟨sd, b, hst, fun b' => simAway_intro (m := m + 1) (sd := sd) (i := 0) (b := b')
    (by simp) (by rw [head_apply_right]; omega) (by rw [head_apply_right]; omega) ?_
    (by rw [head_apply_right]; simpa using hpos)⟩
  refine hT.extend (by omega) (fun p hp hpm hpm1 => ?_) (fun _ => ?_) ?_
  · rw [rd_apply, Function.update_of_ne (by rw [hhead]; exact hpm1)]
    exact h₁ p hp hpm
  · rw [rd_apply, Function.update_of_ne (by rw [hhead]; omega)]
    exact h₂
  · rw [rd_apply, hhead, Function.update_self, h₁ (m + 1) (by omega) (by omega)]
    have : ¬ (m + 1 = 0) := by omega
    simp [this]

/-- The letter of `M` under its head, read from the tape of the normalised machine. -/
theorem scanned_eq {κ : (norm M).Config} {c : M.Config} {sd : Bool} {m : ℤ}
    (h0 : 0 ≤ κ.head) (hm : κ.head ≤ m) (hrep : Rep (rd κ) m c.tape)
    (hpos : c.head = pos sd κ.head) : c.scanned = sel sd (rd κ κ.head) := by
  have hx := (hrep κ.head h0).1 hm
  rw [hx, ATM.Config.scanned, hpos]
  cases sd <;> simp [sel, pos]

/-- Offering the next transition: the machine steps to the right, and back. -/
theorem adv_sim {κ : (norm M).Config} {c : M.Config} {sd : Bool} {m : ℤ}
    (h0 : 0 ≤ κ.head) (hm : κ.head ≤ m) (hrep : Rep (rd κ) m c.tape)
    (hpos : c.head = pos sd κ.head) (j : Idx M) (b' : Bool) :
    SimAway (κ.apply (mk (sAway c.state sd j b', rd κ κ.head, .right))) c := by
  refine simAway_intro (m := m) (sd := sd) (i := j) (b := b') (by simp)
    (by rw [head_apply_right]; omega) (by rw [head_apply_right]; omega) ?_
    (by rw [head_apply_right]; simpa using hpos)
  rw [rd_apply]
  simpa using hrep

/-- Performing a transition of `M`: the resulting configuration stands for the successor
configuration of `M`. -/
theorem take_sim {κ : (norm M).Config} {c : M.Config} {sd : Bool} {m : ℤ}
    (h0 : 0 ≤ κ.head) (hm : κ.head ≤ m) (hrep : Rep (rd κ) m c.tape)
    (hpos : c.head = pos sd κ.head) (t : M.Transition) :
    Sim (κ.apply (mk (take sd (rd κ κ.head) t))) (c.apply t) ∧
      idx (st (κ.apply (mk (take sd (rd κ κ.head) t)))) = 0 := by
  have hx := (hrep κ.head h0).1 hm
  obtain ⟨q₂, a₂, d⟩ := t
  have hrep' : Rep (Function.update (rd κ) κ.head (wr sd (rd κ κ.head) a₂)) m
      (c.apply (q₂, a₂, d)).tape := by
    have := hrep.write sd h0 hm a₂
    rw [← hpos] at this
    exact this
  simp only [take]
  by_cases hmr : movesRight sd d = true
  · have hhead : (c.apply (q₂, a₂, d)).head = pos sd (κ.head + 1) := by
      cases sd <;> cases d <;> simp [movesRight] at hmr
      · simp [ATM.Config.apply, pos, hpos]
        omega
      · simp [ATM.Config.apply, pos, hpos]
    rw [if_pos hmr]
    by_cases hf : (rd κ κ.head).2.2.2 = true
    · have hpm : κ.head = m := by
        rw [hx] at hf
        simpa using hf
      rw [if_pos hf]
      refine ⟨.inr (.inr (.inl (simCook_intro (m := m) (sd := sd) (b := false)
        (T := Function.update (rd κ) κ.head (wr sd (rd κ κ.head) a₂)) (by simp; rfl) hrep'
        (by omega) (by rw [head_apply_right, hpm]) (fun p _ hpm' => ?_) ?_
        (by rw [head_apply_right]; exact hhead)))), by simp [idx]⟩
      · rw [rd_apply, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      · rw [rd_apply, ← hpm, Function.update_self, Function.update_self]
    · rw [if_neg hf]
      have hpm : κ.head ≠ m := by
        rw [hx] at hf
        simpa using hf
      have hcl : clearF (wr sd (rd κ κ.head) a₂) = wr sd (rd κ κ.head) a₂ := by
        simp only [Bool.not_eq_true] at hf
        cases sd <;> simp [clearF, wr, hf]
      refine ⟨.inl ⟨sd, 0, false, m, by simp; rfl, by rw [head_apply_right]; omega,
        by rw [head_apply_right]; omega, ?_, by rw [head_apply_right]; exact hhead⟩,
        by simp [idx]⟩
      rw [rd_apply, hcl]
      exact hrep'
  · rw [if_neg hmr]
    by_cases hz : (rd κ κ.head).2.2.1 = true
    · have hp0 : κ.head = 0 := by
        rw [hx] at hz
        simpa using hz
      have hhead : (c.apply (q₂, a₂, d)).head = pos (!sd) 0 := by
        cases sd <;> cases d <;> simp [movesRight] at hmr <;>
          simp [ATM.Config.apply, pos, hpos, hp0]
      rw [if_pos hz]
      refine ⟨.inr (.inl (simAway_intro (m := m) (sd := !sd) (i := 0) (b := false)
        (by simp; rfl) (by rw [head_apply_right]; omega) (by rw [head_apply_right]; omega) ?_
        (by rw [head_apply_right, hp0]; simpa using hhead))), by simp [idx]⟩
      rw [rd_apply]
      exact hrep'
    · rw [if_neg hz]
      have hp0 : κ.head ≠ 0 := by
        rw [hx] at hz
        simpa using hz
      have hhead : (c.apply (q₂, a₂, d)).head = pos sd (κ.head - 1) := by
        cases sd <;> cases d <;> simp [movesRight] at hmr <;>
          simp [ATM.Config.apply, pos, hpos]
      refine ⟨.inl ⟨sd, 0, false, m, by simp; rfl, by rw [head_apply_left]; omega,
        by rw [head_apply_left]; omega, ?_, by rw [head_apply_left]; exact hhead⟩,
        by simp [idx]⟩
      rw [rd_apply]
      exact hrep'

/-! ### The steps of the normalised machine -/

/-- The two transitions at the simulated head behind the end of the list of transitions: both
lead to a final state, the accepting one if the state of `M` is universal. -/
theorem home_trans_none {q : M.State} {sd : Bool} {i : Idx M} {b : Bool} (x : L M)
    (hi : (cands M)[i.val]? = none) :
    trans (sHome q sd i b) x =
      ((sFin (isUniv (M.kind q)), (M.blank, M.blank, false, false), .right),
        (sFin (isUniv (M.kind q)), (M.blank, M.blank, false, true), .right)) := by
  simp only [trans, hi]

open Classical in
/-- The two transitions at the simulated head when the transition `t` is offered. -/
theorem home_trans_some {q : M.State} {sd : Bool} {i : Idx M} {b : Bool} (x : L M)
    {t : M.Transition} (hi : (cands M)[i.val]? = some t) :
    trans (sHome q sd i b) x =
      (if t ∈ M.δ q (sel sd x) ∧ M.kind q ≠ .rejecting then take sd x t
        else (sAway q sd (nx i) true, x, .right),
        (sAway q sd (nx i) false, x, .right)) := by
  simp only [trans, hi]

/-- A state with two transitions that differ in the spare bit only: both successors stand for
the same configuration of `M`. -/
theorem det_step {κ : (norm M).Config} {c : M.Config} (f : Bool → St M × L M × Dir)
    (hk : kindT (st κ) = .existential) (ht : trans (st κ) (rd κ κ.head) = (f false, f true))
    (hf : ∀ b', Sim (κ.apply (mk (f b'))) c ∧ idx (f b').1 = idx (st κ) ∧
      pot (f b').1 < pot (st κ)) :
    (norm M).kind κ.state = .existential ∧ (∃ κ', (norm M).Step κ κ') ∧
      ∀ κ', (norm M).Step κ κ' →
        Sim κ' c ∧ idx (st κ') = idx (st κ) ∧ pot (st κ') < pot (st κ) := by
  have hnh : ¬ (norm M).Halting κ.state := by
    rw [ATM.Halting, kind_eq, hk]
    simp
  refine ⟨hk, ⟨_, step_iff.mpr ⟨hnh, .inl rfl⟩⟩, fun κ' hs => ?_⟩
  obtain ⟨-, rfl | rfl⟩ := step_iff.mp hs
  · rw [ht]
    simpa using hf false
  · rw [ht]
    simpa using hf true

/-- The steps away from the simulated head: the state is existential, there is a step, and
every step leads to a configuration that stands for the same configuration of `M`. -/
theorem mid_step {κ : (norm M).Config} {c : M.Config}
    (h : SimAway κ c ∨ SimCook κ c ∨ SimInit κ c) :
    (norm M).kind κ.state = .existential ∧ (∃ κ', (norm M).Step κ κ') ∧
      ∀ κ', (norm M).Step κ κ' →
        Sim κ' c ∧ idx (st κ') = idx (st κ) ∧ pot (st κ') < pot (st κ) := by
  rcases h with ⟨sd, i, b, hst, h⟩ | ⟨sd, b, hst, h⟩ | ⟨hst, h⟩
  · exact det_step (fun b' => (sHome c.state sd i b', rd κ κ.head, .left))
      (by rw [hst]; rfl) (by rw [hst]; rfl)
      (fun b' => ⟨.inl (h b'), by rw [hst]; rfl, by rw [hst]; simp [pot]⟩)
  · exact det_step (fun b' => (sAway c.state sd 0 b', cookL (rd κ κ.head) false, .right))
      (by rw [hst]; rfl) (by rw [hst]; rfl)
      (fun b' => ⟨.inr (.inl (h b')), by rw [hst]; rfl, by rw [hst]; simp [pot]⟩)
  · exact det_step (fun b' => (sAway M.init true 0 b', cookL (rd κ κ.head) true, .right))
      (by rw [hst]; rfl) (by rw [hst]; rfl)
      (fun b' => ⟨.inr (.inl (h b')), by rw [hst]; rfl, by rw [hst]; simp [pot]⟩)

open Classical in
/-- The steps at the simulated head. Behind the end of the list of transitions the machine
halts. Otherwise it has two successors: the second offers the next transition, and the first
performs the offered transition if `M` can apply it, and offers the next transition if not. -/
theorem home_step {κ : (norm M).Config} {c : M.Config} (h : SimHome κ c) :
    (norm M).kind κ.state =
        (match M.kind c.state with
          | .rejecting => .existential
          | k => k) ∧
      1 ≤ pot (st κ) ∧
      ((cands M)[idx (st κ)]? = none → ∀ κ', (norm M).Step κ κ' →
        st κ' = sFin (isUniv (M.kind c.state)) ∧ 0 ≤ κ'.head) ∧
      ∀ t, (cands M)[idx (st κ)]? = some t → ∃ κ₁ κ₂,
        (∀ κ', (norm M).Step κ κ' ↔ ¬ (norm M).Halting κ.state ∧ (κ' = κ₁ ∨ κ' = κ₂)) ∧
        (Sim κ₂ c ∧ idx (st κ₂) = idx (st κ) + 1 ∧ pot (st κ₂) < pot (st κ)) ∧
        (t ∈ M.δ c.state c.scanned ∧ M.kind c.state ≠ .rejecting →
          Sim κ₁ (c.apply t) ∧ idx (st κ₁) = 0) ∧
        (¬ (t ∈ M.δ c.state c.scanned ∧ M.kind c.state ≠ .rejecting) →
          Sim κ₁ c ∧ idx (st κ₁) = idx (st κ) + 1 ∧ pot (st κ₁) < pot (st κ)) := by
  obtain ⟨sd, i, b, m, hst, h0, hm, hrep, hpos⟩ := h
  have hidx : idx (st κ) = i.val := by rw [hst]; rfl
  have hpot : pot (st κ) = 2 * ((cands M).length - i.val) + 1 := by rw [hst]; rfl
  refine ⟨by rw [kind_eq, hst]; rfl, by omega, fun hi κ' hs => ?_, fun t hi => ?_⟩
  · rw [hidx] at hi
    have htr := home_trans_none (q := c.state) (sd := sd) (b := b) (rd κ κ.head) hi
    rw [← hst] at htr
    obtain ⟨-, rfl | rfl⟩ := step_iff.mp hs <;> rw [htr] <;>
      exact ⟨by simp, by rw [head_apply_right]; omega⟩
  · rw [hidx] at hi
    have hlt : i.val < (cands M).length := (List.getElem?_eq_some_iff.mp hi).1
    have hnx : (nx i).val = i.val + 1 := by
      simp only [nx]
      omega
    have hadv : ∀ b', Sim (κ.apply (mk (sAway c.state sd (nx i) b', rd κ κ.head, .right))) c ∧
        idx (st (κ.apply (mk (sAway c.state sd (nx i) b', rd κ κ.head, .right)))) =
          idx (st κ) + 1 ∧
        pot (st (κ.apply (mk (sAway c.state sd (nx i) b', rd κ κ.head, .right)))) <
          pot (st κ) := by
      intro b'
      refine ⟨.inr (.inl (adv_sim h0 hm hrep hpos (nx i) b')), ?_, ?_⟩
      · rw [st_apply, hidx]
        exact hnx
      · rw [st_apply, hpot]
        simp only [pot, hnx]
        omega
    have htr := home_trans_some (q := c.state) (sd := sd) (b := b) (rd κ κ.head) hi
    rw [← hst] at htr
    refine ⟨_, _, fun κ' => step_iff, ?_, fun ha => ?_, fun ha => ?_⟩
    · rw [htr]
      exact hadv false
    · rw [htr, if_pos (by rw [← scanned_eq h0 hm hrep hpos]; exact ha)]
      exact take_sim h0 hm hrep hpos t
    · rw [htr, if_neg (by rw [← scanned_eq h0 hm hrep hpos]; exact ha)]
      exact hadv true

/-- A step of the normalised machine from a configuration that stands for a configuration `c`
of `M` leads to a configuration that stands for `c` again, or performs a transition of `M`,
or leads to a final state at the end of the list of transitions. -/
theorem sim_step {κ κ' : (norm M).Config} {c : M.Config} (h : Sim κ c)
    (hs : (norm M).Step κ κ') :
    (Sim κ' c ∧ idx (st κ) ≤ idx (st κ') ∧ pot (st κ') < pot (st κ) ∧
        (idx (st κ') = idx (st κ) ∨ SimHome κ c)) ∨
      (∃ t, (cands M)[idx (st κ)]? = some t ∧ ¬ M.Halting c.state ∧
        t ∈ M.δ c.state c.scanned ∧ Sim κ' (c.apply t) ∧ idx (st κ') = 0 ∧
        (norm M).kind κ.state = M.kind c.state ∧ 1 ≤ pot (st κ)) ∨
      ((cands M)[idx (st κ)]? = none ∧
        st κ' = sFin (isUniv (M.kind c.state)) ∧ 0 ≤ κ'.head ∧ 1 ≤ pot (st κ)) := by
  rcases h with h | h
  · obtain ⟨hk, hp, hnone, hsome⟩ := home_step h
    obtain hi | ⟨t, hi⟩ : (cands M)[idx (st κ)]? = none ∨
        ∃ t, (cands M)[idx (st κ)]? = some t := by
      cases (cands M)[idx (st κ)]? <;> simp
    · exact .inr (.inr ⟨hi, (hnone hi κ' hs).1, (hnone hi κ' hs).2, hp⟩)
    · obtain ⟨κ₁, κ₂, hiff, h₂, happ, hnapp⟩ := hsome t hi
      obtain ⟨hnh, rfl | rfl⟩ := (hiff κ').mp hs
      · by_cases ha : t ∈ M.δ c.state c.scanned ∧ M.kind c.state ≠ .rejecting
        · have hkc : (norm M).kind κ.state = M.kind c.state := by
            rw [hk]
            cases hkc : M.kind c.state <;> first | rfl | exact absurd hkc ha.2
          refine .inr (.inl ⟨t, hi, ?_, ha.1, (happ ha).1, (happ ha).2, hkc, hp⟩)
          rintro (hacc | hrej)
          · exact hnh (.inl (hkc.trans hacc))
          · exact ha.2 hrej
        · exact .inl ⟨(hnapp ha).1, by rw [(hnapp ha).2.1]; omega, (hnapp ha).2.2, .inr h⟩
      · exact .inl ⟨h₂.1, by rw [h₂.2.1]; omega, h₂.2.2, .inr h⟩
  · obtain ⟨-, -, hall⟩ := mid_step h
    obtain ⟨h1, h2, h3⟩ := hall κ' hs
    exact .inl ⟨h1, h2.ge, h3, .inl h2⟩

/-! ### The running time -/

/-- A computation path of the normalised machine from a configuration that stands for a
configuration `c₀` of `M` follows a computation path of `M` from `c₀`, with at most
`2 * |cands| + 3` steps for every step of `M`; the head is never left of cell `0`. -/
theorem reach_sim {κ₀ : (norm M).Config} {c₀ : M.Config} (h₀ : Sim κ₀ c₀) {j : ℕ}
    {κ : (norm M).Config} (hr : (norm M).ReachIn j κ₀ κ) :
    ∃ c n, M.ReachIn n c₀ c ∧ (Sim κ c ∨ ∃ a, st κ = sFin a) ∧ 0 ≤ κ.head ∧
      j + pot (st κ) ≤ (2 * (cands M).length + 3) * (n + 1) := by
  induction hr with
  | zero κ₁ =>
    refine ⟨c₀, 0, .zero _, .inl h₀, sim_head h₀, ?_⟩
    have := pot_le (st κ₁)
    omega
  | @succ j κ₁ κ κ' _ hs ih =>
    obtain ⟨c, n, hreach, hsim | ⟨a, ha⟩, -, hle⟩ := ih h₀
    · rcases sim_step hsim hs with ⟨h1, -, h3, -⟩ | ⟨t, -, hnh, ht, h1, -, -, hp⟩ |
          ⟨-, hfin, hhead, hp⟩
      · exact ⟨c, n, hreach, .inl h1, sim_head h1, by omega⟩
      · refine ⟨c.apply t, n + 1, hreach.succ ⟨hnh, t, ht, rfl⟩, .inl h1, sim_head h1, ?_⟩
        have := pot_le (st κ')
        have e : (2 * (cands M).length + 3) * (n + 1 + 1) =
            (2 * (cands M).length + 3) * (n + 1) + (2 * (cands M).length + 3) := by ring
        omega
      · refine ⟨c, n, hreach, .inr ⟨_, hfin⟩, hhead, ?_⟩
        have : pot (st κ') = 0 := by rw [hfin]; rfl
        omega
    · exfalso
      obtain ⟨hnh, -⟩ := hs
      apply hnh
      rw [ATM.Halting, kind_eq, ha]
      cases a <;> simp [kindT]

/-! ### Acceptance -/

/-- The configuration `c` of `M` is accepting through the transitions from position `i` of
the list on: its state is accepting, or existential with an accepting successor by such a
transition, or universal with all successors by such transitions accepting. -/
def AccFrom (c : M.Config) (i : ℕ) : Prop :=
  M.kind c.state = .accepting ∨
    (M.kind c.state = .existential ∧ ∃ (j : ℕ) (t : M.Transition), i ≤ j ∧
      (cands M)[j]? = some t ∧ t ∈ M.δ c.state c.scanned ∧ M.Accepting (c.apply t)) ∨
    (M.kind c.state = .universal ∧ ∀ (j : ℕ) (t : M.Transition), i ≤ j →
      (cands M)[j]? = some t → t ∈ M.δ c.state c.scanned → M.Accepting (c.apply t))

/-- For a state that is not universal, fewer transitions are left from a later position. -/
theorem AccFrom.mono {c : M.Config} {i i' : ℕ} (h : AccFrom c i') (hi : i ≤ i')
    (hk : M.kind c.state ≠ .universal) : AccFrom c i := by
  rcases h with h | ⟨hk', j, t, hj, h⟩ | ⟨hk', -⟩
  · exact .inl h
  · exact .inr (.inl ⟨hk', j, t, hi.trans hj, h⟩)
  · exact absurd hk' hk

/-- Accepting through all transitions is accepting. -/
theorem AccFrom.accepting {c : M.Config} (h : AccFrom c 0) : M.Accepting c := by
  rcases h with h | ⟨hk, j, t, -, -, ht, hacc⟩ | ⟨hk, h⟩
  · exact .accepting c h
  · exact .existential c _ hk ⟨by simp [ATM.Halting, hk], t, ht, rfl⟩ hacc
  · refine .universal c hk ?_
    rintro c' ⟨-, t, ht, rfl⟩
    obtain ⟨j, hj⟩ := mem_cands t
    exact h j t (Nat.zero_le _) hj ht

/-- A configuration in the rejecting final state is not accepting. -/
theorem not_accepting_fin_false {κ : (norm M).Config} (h : st κ = sFin false) :
    ¬ (norm M).Accepting κ := by
  intro hacc
  have hk : (norm M).kind κ.state = .rejecting := by rw [kind_eq, h]; rfl
  cases hacc with
  | accepting _ h' => rw [hk] at h'; cases h'
  | existential _ _ h' => rw [hk] at h'; cases h'
  | universal _ h' => rw [hk] at h'; cases h'

/-- If the normalised machine accepts from a configuration that stands for `c`, then `c` is
accepting through the transitions that are still to be offered. -/
theorem acc_fwd {κ : (norm M).Config} (hκ : (norm M).Accepting κ) :
    ∀ c, Sim κ c → AccFrom c (idx (st κ)) := by
  induction hκ with
  | accepting κ hk =>
    intro c h
    rcases h with h | h
    · have := (home_step h).1
      rw [hk] at this
      left
      cases hkc : M.kind c.state <;> rw [hkc] at this <;> first | rfl | cases this
    · have := (mid_step h).1
      rw [hk] at this
      cases this
  | existential κ κ' hk hs hacc' ih =>
    intro c h
    rcases sim_step h hs with ⟨h1, h2, -, h4⟩ | ⟨t, hi, -, ht, h1, h0, hkk, -⟩ |
        ⟨hi, hfin, -, -⟩
    · rcases h4 with h4 | h4
      · rw [← h4]
        exact ih c h1
      · refine (ih c h1).mono h2 fun hu => ?_
        have := (home_step h4).1
        rw [hk, hu] at this
        cases this
    · have hacc := ih _ h1
      rw [h0] at hacc
      exact .inr (.inl ⟨by rw [← hkk, hk], idx (st κ), t, le_rfl, hi, ht, hacc.accepting⟩)
    · have hu : M.kind c.state = .universal := by
        cases hkc : M.kind c.state <;> rw [hkc] at hfin <;>
          first | rfl | exact absurd hacc' (not_accepting_fin_false hfin)
      refine .inr (.inr ⟨hu, fun j t hj hjt => ?_⟩)
      have h1 := List.getElem?_eq_none_iff.mp hi
      have h2 := (List.getElem?_eq_some_iff.mp hjt).1
      omega
  | universal κ hk _ ih =>
    intro c h
    rcases h with h | h
    · obtain ⟨hkk, -, -, hsome⟩ := home_step h
      have hkc : M.kind c.state = .universal := by
        rw [hk] at hkk
        cases hkc : M.kind c.state <;> rw [hkc] at hkk <;> first | rfl | cases hkk
      have hnh : ¬ (norm M).Halting κ.state := by simp [ATM.Halting, hk]
      refine .inr (.inr ⟨hkc, fun j t hj hjt ht => ?_⟩)
      obtain hi | ⟨t', hi⟩ : (cands M)[idx (st κ)]? = none ∨
          ∃ t, (cands M)[idx (st κ)]? = some t := by
        cases (cands M)[idx (st κ)]? <;> simp
      · have h1 := List.getElem?_eq_none_iff.mp hi
        have h2 := (List.getElem?_eq_some_iff.mp hjt).1
        omega
      · obtain ⟨κ₁, κ₂, hiff, h₂, happ, -⟩ := hsome t' hi
        rcases Nat.eq_or_lt_of_le hj with rfl | hlt
        · obtain rfl : t' = t := by
            rw [hi] at hjt
            exact Option.some.inj hjt
          have h1 := happ ⟨ht, by rw [hkc]; simp⟩
          have hacc := ih κ₁ ((hiff κ₁).mpr ⟨hnh, .inl rfl⟩) _ h1.1
          rw [h1.2] at hacc
          exact hacc.accepting
        · have hacc := ih κ₂ ((hiff κ₂).mpr ⟨hnh, .inr rfl⟩) c h₂.1
          rw [h₂.2.1] at hacc
          rcases hacc with h' | ⟨h', -⟩ | ⟨-, h'⟩
          · rw [hkc] at h'
            cases h'
          · rw [hkc] at h'
            cases h'
          · exact h' j t hlt hjt ht
    · have := (mid_step h).1
      rw [hk] at this
      cases this

/-- Acceptance of the normalised machine from the configurations that stand for `c` and offer
a transition up to position `j` follows from its acceptance at the simulated head. -/
theorem acc_of_home {c : M.Config} (j : ℕ)
    (H : ∀ κ, SimHome κ c → idx (st κ) ≤ j →
      (∀ κ', Sim κ' c → idx (st κ') ≤ j → pot (st κ') < pot (st κ) →
        (norm M).Accepting κ') → (norm M).Accepting κ) :
    ∀ κ, Sim κ c → idx (st κ) ≤ j → (norm M).Accepting κ := by
  suffices h : ∀ n κ, Sim κ c → idx (st κ) ≤ j → pot (st κ) = n → (norm M).Accepting κ from
    fun κ h' hj => h _ κ h' hj rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro κ h hj hn
    rcases h with h | h
    · exact H κ h hj fun κ' h' hj' hlt => ih _ (hn ▸ hlt) κ' h' hj' rfl
    · obtain ⟨hk, ⟨κ', hs⟩, hall⟩ := mid_step h
      obtain ⟨h1, h2, h3⟩ := hall κ' hs
      exact .existential κ κ' hk hs (ih _ (hn ▸ h3) κ' h1 (h2 ▸ hj) rfl)

/-- If `c` is accepting, the normalised machine accepts from every configuration that stands
for `c` and offers the first transition. -/
theorem acc_bwd {c : M.Config} (hc : M.Accepting c) :
    ∀ κ, Sim κ c → idx (st κ) = 0 → (norm M).Accepting κ := by
  induction hc with
  | accepting c hk =>
    intro κ h _
    refine acc_of_home (cands M).length (fun κ h _ _ => .accepting κ ?_) κ h (idx_le _)
    rw [(home_step h).1, hk]
  | existential c c' hk hs _ ih =>
    intro κ h hi
    obtain ⟨-, t, ht, rfl⟩ := hs
    obtain ⟨j, hj⟩ := mem_cands t
    refine acc_of_home j (fun κ h hle hlow => ?_) κ h (by omega)
    obtain ⟨hkk, -, -, hsome⟩ := home_step h
    rw [hk] at hkk
    have hnh : ¬ (norm M).Halting κ.state := by simp [ATM.Halting, hkk]
    have hlt := (List.getElem?_eq_some_iff.mp hj).1
    obtain ⟨t', hi'⟩ : ∃ t', (cands M)[idx (st κ)]? = some t' :=
      ⟨_, List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨κ₁, κ₂, hiff, h₂, happ, -⟩ := hsome t' hi'
    rcases Nat.eq_or_lt_of_le hle with heq | hlt'
    · obtain rfl : t' = t := by
        rw [heq, hj] at hi'
        exact (Option.some.inj hi').symm
      have h1 := happ ⟨ht, by rw [hk]; simp⟩
      exact .existential κ κ₁ hkk ((hiff κ₁).mpr ⟨hnh, .inl rfl⟩) (ih κ₁ h1.1 h1.2)
    · exact .existential κ κ₂ hkk ((hiff κ₂).mpr ⟨hnh, .inr rfl⟩)
        (hlow κ₂ h₂.1 (by omega) h₂.2.2)
  | universal c hk _ ih =>
    intro κ h _
    refine acc_of_home (cands M).length (fun κ h _ hlow => ?_) κ h (idx_le _)
    have hkk := (home_step h).1
    rw [hk] at hkk
    refine .universal κ hkk fun κ' hs => ?_
    rcases sim_step (.inl h) hs with ⟨h1, -, h3, -⟩ | ⟨t, -, hnh, ht, h1, h0, -, -⟩ |
        ⟨-, hfin, -, -⟩
    · exact hlow κ' h1 (idx_le _) h3
    · exact ih _ ⟨hnh, t, ht, rfl⟩ κ' h1 h0
    · refine .accepting κ' ?_
      rw [kind_eq, hfin, hk]
      rfl

/-! ### The initial configuration and the properties of a normalised machine -/

/-- The letter of `M` that a letter of the normalised machine stands for in the input. -/
noncomputable def dec (a : (norm M).Letter) : M.Letter := ((encL M).symm a).1

/-- The letter of the normalised machine that stands for a letter of `M` in the input. -/
noncomputable def emb (M : ATM) : M.Letter ↪ (norm M).Letter :=
  ⟨fun a => encL M (a, M.blank, false, false), fun a a' h => by simpa using h⟩

/-- A letter of `M` stands for itself. -/
theorem dec_emb (a : M.Letter) : dec (emb M a) = a := by
  change ((encL M).symm (encL M (a, M.blank, false, false))).1 = a
  rw [Equiv.symm_apply_apply]

/-- The initial configuration is in the initial state. -/
theorem st_initial (w : List (norm M).Letter) : st ((norm M).initial w) = sInit :=
  (encS M).symm_apply_apply sInit

/-- The blank of the normalised machine holds two blanks of `M` and no mark. -/
theorem rd_blank : (encL M).symm (norm M).blank = (M.blank, M.blank, false, false) :=
  (encL M).symm_apply_apply _

/-- The initial configuration of the normalised machine on a word stands for the initial
configuration of `M` on the word of the letters it stands for. -/
theorem sim_initial (w : List (norm M).Letter) :
    Sim ((norm M).initial w) (M.initial (w.map dec)) ∧
      idx (st ((norm M).initial w)) = 0 := by
  have hrep : Rep (rd ((norm M).initial w)) (-1) (M.initial (w.map dec)).tape := by
    intro p hp
    refine ⟨fun h => absurd h (by omega), fun _ => ⟨?_, ?_⟩⟩
    · simp only [ATM.initial, rd, if_pos hp]
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
      cases w[p.toNat]? <;> simp [dec, rd_blank]
    · simp only [ATM.initial]
      rw [if_neg (by omega)]
  refine ⟨.inr (.inr (.inr ⟨st_initial w, fun b' => simAway_intro (m := 0) (sd := true)
    (i := 0) (b := b') (by simp; rfl) (by rw [head_apply_right]; simp [ATM.initial])
    (by rw [head_apply_right]; simp [ATM.initial]) ?_
    (by rw [head_apply_right]; simp [ATM.initial, pos])⟩)), by rw [st_initial]; rfl⟩
  have h := hrep.extend (T₂ := rd (((norm M).initial w).apply (mk (sAway M.init true 0 b',
    cookL (rd ((norm M).initial w) ((norm M).initial w).head) true, .right)))) le_rfl
    (fun p _ _ hp1 => by
      rw [rd_apply]
      exact Function.update_of_ne (by simpa [ATM.initial] using hp1) _ _)
    (fun h => absurd h (by omega))
    (by
      rw [rd_apply]
      simp [ATM.initial])
  simpa using h

/-- The rejecting final state is the only rejecting state. -/
theorem kindT_rej_iff (s : St M) : kindT s = .rejecting ↔ s = sFin false := by
  rcases s with _ | ⟨q, sd, i, b⟩ | ⟨q, sd, i, b⟩ | ⟨q, sd, b⟩ | a
  · simp [kindT]
  · simp only [kindT]
    cases M.kind q <;> simp
  · simp [kindT]
  · simp [kindT]
  · cases a <;> simp [kindT]

/-- The two transitions of a state that is not halting are distinct. -/
theorem trans_ne (s : St M) (x : L M) (h : ¬ (kindT s = .accepting ∨ kindT s = .rejecting)) :
    (trans s x).1 ≠ (trans s x).2 := by
  rcases s with _ | ⟨q, sd, i, b⟩ | ⟨q, sd, i, b⟩ | ⟨q, sd, b⟩ | a
  · simp [trans]
  · obtain hi | ⟨t, hi⟩ : (cands M)[i.val]? = none ∨ ∃ t, (cands M)[i.val]? = some t := by
      cases (cands M)[i.val]? <;> simp
    · rw [home_trans_none _ hi]
      simp
    · rw [home_trans_some _ hi]
      split_ifs with ha
      · simp only [take]
        split_ifs <;> simp
      · simp
  · simp [trans]
  · simp [trans]
  · exfalso
    apply h
    cases a <;> simp [kindT]

end Normalisation

/-- Paper: "Following Kieroński, we assume without loss of generality that `q₀` is the
initial and `q_rej` the only rejecting state, that every non-halting configuration has exactly
two successor configurations, and that the head never moves left of its initial position; this
affects the running time only by a constant factor."
The paper states this without proof. It refers to Kieroński (pp. 1671–1672) for it.
Stated without the hypothesis `1 ≤ k` of the theorem `Normalisation.normalisation` below: it
is not needed.
Paper uses: none -/
theorem Normalisation.step1 (M : ATM) (k : ℕ)
    (hM : M.WorksInTime fun n => 2 ^ (n ^ k)) :
    ∃ (M' : ATM) (ι : M.Letter ↪ M'.Letter)
      (t₁ t₂ : M'.State → M'.Letter → M'.Transition) (rej : M'.State) (c : ℕ),
      M'.Normal t₁ t₂ rej ∧
      M'.WorksInTime (fun n => c * 2 ^ (n ^ k)) ∧
      ∀ u : List M.Letter, M'.Accepts (u.map ι) ↔ M.Accepts u := by
  refine ⟨Normalisation.norm M, Normalisation.emb M,
    fun q a => Normalisation.mk
      (Normalisation.trans ((Normalisation.encS M).symm q) ((Normalisation.encL M).symm a)).1,
    fun q a => Normalisation.mk
      (Normalisation.trans ((Normalisation.encS M).symm q) ((Normalisation.encL M).symm a)).2,
    Normalisation.encS M (Normalisation.sFin false),
    2 * (2 * (Normalisation.cands M).length + 3), ⟨fun q => ?_, fun q a hq => ?_,
      fun u j c hr => ?_⟩, fun u j κ hr => ?_, fun u => ?_⟩
  · change Normalisation.kindT ((Normalisation.encS M).symm q) = .rejecting ↔ _
    rw [Normalisation.kindT_rej_iff, Equiv.symm_apply_eq]
  · exact ⟨rfl, fun h => Normalisation.trans_ne _ _ hq (Normalisation.mk_injective h)⟩
  · obtain ⟨_, _, _, _, h0, _⟩ := Normalisation.reach_sim (Normalisation.sim_initial u).1 hr
    exact h0
  · obtain ⟨c, n, hreach, -, -, hle⟩ :=
      Normalisation.reach_sim (Normalisation.sim_initial u).1 hr
    have hn : n ≤ 2 ^ (u.length ^ k) := by
      have := hM _ n c hreach
      simpa using this
    have hpos : 0 < 2 ^ (u.length ^ k) := Nat.pos_of_ne_zero (by positivity)
    calc j ≤ (2 * (Normalisation.cands M).length + 3) * (n + 1) := by omega
      _ ≤ (2 * (Normalisation.cands M).length + 3) * (2 * 2 ^ (u.length ^ k)) :=
        Nat.mul_le_mul_left _ (by omega)
      _ = 2 * (2 * (Normalisation.cands M).length + 3) * 2 ^ (u.length ^ k) := by ring
  · have hsim := Normalisation.sim_initial (u.map (Normalisation.emb M))
    have hmap : (u.map (Normalisation.emb M)).map Normalisation.dec = u := by
      simp [Function.comp_def, Normalisation.dec_emb]
    rw [hmap] at hsim
    constructor
    · intro h
      have hacc := Normalisation.acc_fwd h _ hsim.1
      rw [hsim.2] at hacc
      exact hacc.accepting
    · intro h
      exact Normalisation.acc_bwd h _ hsim.1 hsim.2

/-- Paper: "Hence there is a constant `r`, which does not depend on `u`, such that, for
`N := n ^ k + r`, we have `n < 2 ^ N`, and every computation path of `M` on `u` has fewer than
`2 ^ N` steps."
The paper states this without proof.
Paper uses: none -/
theorem Normalisation.step2 (M : ATM) (k c : ℕ) (hk : 1 ≤ k)
    (hM : M.WorksInTime fun n => c * 2 ^ (n ^ k)) :
    ∃ r : ℕ, ∀ u : List M.Letter,
      u.length < 2 ^ (u.length ^ k + r) ∧
      ∀ (j : ℕ) (conf : M.Config), M.ReachIn j (M.initial u) conf →
        j < 2 ^ (u.length ^ k + r) := by
  refine ⟨c + 1, fun u => ⟨?_, fun j conf hj => ?_⟩⟩
  · calc u.length < 2 ^ u.length := Nat.lt_two_pow_self
      _ ≤ 2 ^ (u.length ^ k + (c + 1)) :=
        Nat.pow_le_pow_right (by norm_num)
          ((Nat.le_self_pow (by omega) _).trans (Nat.le_add_right _ _))
  · have h1 : j ≤ c * 2 ^ (u.length ^ k) := hM u j conf hj
    have h2 : c < 2 ^ (c + 1) :=
      Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ c))
    have h3 : 0 < 2 ^ (u.length ^ k) := Nat.pos_of_ne_zero (by positivity)
    calc j ≤ c * 2 ^ (u.length ^ k) := h1
      _ < 2 ^ (c + 1) * 2 ^ (u.length ^ k) := Nat.mul_lt_mul_of_pos_right h2 h3
      _ = 2 ^ (u.length ^ k + (c + 1)) := by ring

/-- In `j` steps the head moves at most `j` cells to the right. -/
theorem Normalisation.head_le_steps (M : ATM) {j : ℕ} {c c' : M.Config}
    (h : M.ReachIn j c c') : c'.head ≤ c.head + j := by
  induction h with
  | zero => simp
  | succ _ hs ih =>
    obtain ⟨-, t, -, rfl⟩ := hs
    obtain ⟨q, a, d⟩ := t
    cases d <;> simp only [ATM.Config.apply] <;> push_cast <;> omega

/-- Paper: "Thus every computation tree of `M` on `u` fits into the `N`-configuration tree:
configurations at depth `d` are those reached after `d` steps, those at depth `2 ^ N - 1` are
halting, and the head stays on the cells `0, …, 2 ^ N - 1`."
The paper states this without proof.
The clause that configurations at depth `d` are those reached after `d` steps says how the
computation tree is placed in the configuration tree and is not a statement.
Stated without the hypothesis `u.length < 2 ^ N` of the theorem `Normalisation` below: it is
not needed.
Paper uses: none -/
theorem Normalisation.step3 (M : ATM) (t₁ t₂ : M.State → M.Letter → M.Transition)
    (rej : M.State) (hM : M.Normal t₁ t₂ rej) (u : List M.Letter) (N : ℕ)
    (hN : ∀ (j : ℕ) (conf : M.Config), M.ReachIn j (M.initial u) conf → j < 2 ^ N)
    (j : ℕ) (conf : M.Config) (hconf : M.ReachIn j (M.initial u) conf) :
    (j = 2 ^ N - 1 → M.Halting conf.state) ∧ 0 ≤ conf.head ∧ conf.head < 2 ^ N := by
  refine ⟨fun hj => ?_, hM.head_nonneg u j conf hconf, ?_⟩
  · by_contra hnh
    have hmem : t₁ conf.state conf.scanned ∈ M.δ conf.state conf.scanned := by
      rw [(hM.two conf.state conf.scanned hnh).1]
      exact Set.mem_insert _ _
    have hstep : M.Step conf (conf.apply (t₁ conf.state conf.scanned)) :=
      ⟨hnh, _, hmem, rfl⟩
    have hlt := hN (j + 1) _ (hconf.succ hstep)
    have hpos : 0 < 2 ^ N := Nat.pos_of_ne_zero (by positivity)
    omega
  · have h1 := Normalisation.head_le_steps M hconf
    have h2 : j < 2 ^ N := hN j conf hconf
    have h3 : (M.initial u).head = 0 := rfl
    have h4 : (j : ℤ) < 2 ^ N := by exact_mod_cast h2
    omega

/--
---
conclusion: Lax238815.Normalisation.normalisation
---
The paper states this without proof. It makes the assumption without loss of generality and
refers to Kieroński (pp. 1671–1672) for it.
Not in the paper: the normalised machine folds the two halves of the tape of `M` into one,
marks cell `0`, and offers the transitions of `M` one by one; every step of `M` takes a
bounded number of its steps. The hypothesis `1 ≤ k` is not used.
-/
theorem Normalisation.normalisation (M : ATM) (k : ℕ) (_hk : 1 ≤ k)
    (hM : M.WorksInTime fun n => 2 ^ (n ^ k)) :
    ∃ (M' : ATM) (ι : M.Letter ↪ M'.Letter)
      (t₁ t₂ : M'.State → M'.Letter → M'.Transition) (rej : M'.State) (c : ℕ),
      M'.Normal t₁ t₂ rej ∧
      M'.WorksInTime (fun n => c * 2 ^ (n ^ k)) ∧
      ∀ u : List M.Letter, M'.Accepts (u.map ι) ↔ M.Accepts u := by
  -- paper: "Following Kieroński, we assume without loss of generality that q₀ is the initial
  -- and q_rej the only rejecting state, that every non-halting configuration has exactly two
  -- successor configurations, and that the head never moves left of its initial position;
  -- this affects the running time only by a constant factor."
  have h := Lax238815Proofs.Normalisation.step1 M k hM
  exact h

/--
---
conclusion: Lax238815.Normalisation.steps_bound
---
The paper states this without proof. It introduces it by "Hence", referring to the running
time larger by a constant factor only, which is the hypothesis `hM` here.
The evident argument: `r = c + 1`, since `n < 2 ^ n ≤ 2 ^ (n ^ k + r)` for `k ≥ 1`, and a
path of `j` steps has `j ≤ c * 2 ^ (n ^ k) < 2 ^ (c + 1) * 2 ^ (n ^ k)`.
-/
theorem Normalisation.steps_bound (M : ATM) (k c : ℕ) (hk : 1 ≤ k)
    (hM : M.WorksInTime fun n => c * 2 ^ (n ^ k)) :
    ∃ r : ℕ, ∀ u : List M.Letter,
      u.length < 2 ^ (u.length ^ k + r) ∧
      ∀ (j : ℕ) (conf : M.Config), M.ReachIn j (M.initial u) conf →
        j < 2 ^ (u.length ^ k + r) := by
  -- paper: "Hence there is a constant r, which does not depend on u, such that, for
  -- N := n^k + r, we have n < 2^N, and every computation path of M on u has fewer than
  -- 2^N steps."
  have h := Lax238815Proofs.Normalisation.step2 M k c hk hM
  exact h

/--
---
conclusion: Lax238815.Normalisation.fits
---
The paper states this without proof. It introduces it by "Thus".
The evident argument: a non-halting configuration of a normalised machine has a successor,
so a non-halting configuration after `2 ^ N - 1` steps would give a path of `2 ^ N` steps;
the head starts on cell `0`, never moves left of it, and moves by one cell in a step, so
after `j < 2 ^ N` steps it is on one of the cells `0, …, 2 ^ N - 1`. The hypothesis
`u.length < 2 ^ N` is not used.
-/
theorem Normalisation (M : ATM) (t₁ t₂ : M.State → M.Letter → M.Transition) (rej : M.State)
    (hM : M.Normal t₁ t₂ rej) (u : List M.Letter) (N : ℕ) (_hu : u.length < 2 ^ N)
    (hN : ∀ (j : ℕ) (conf : M.Config), M.ReachIn j (M.initial u) conf → j < 2 ^ N)
    (j : ℕ) (conf : M.Config) (hconf : M.ReachIn j (M.initial u) conf) :
    (j = 2 ^ N - 1 → M.Halting conf.state) ∧ 0 ≤ conf.head ∧ conf.head < 2 ^ N := by
  -- paper: "Thus every computation tree of M on u fits into the N-configuration tree:
  -- configurations at depth d are those reached after d steps, those at depth 2^N - 1 are
  -- halting, and the head stays on the cells 0, …, 2^N - 1."
  have h := Lax238815Proofs.Normalisation.step3 M t₁ t₂ rej hM u N hN j conf hconf
  exact h

end Lax238815Proofs
