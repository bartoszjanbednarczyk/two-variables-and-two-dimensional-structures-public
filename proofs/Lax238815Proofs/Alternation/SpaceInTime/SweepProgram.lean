import Lax238815Proofs.Alternation.SpaceInTime.Sweeper
import Lax238815Proofs.Alternation.SpaceInTime.Transducer

/-!
# Sweep programs

A *sweep program* is a finite control graph whose nodes are round trips over the region. In a
node the head starts on the first cell of the region, applies the transducer of the node to the
region from left to right, and reaches the blank behind the last cell. There the final state of
the transducer offers finitely many outcomes: to accept, to reject, or to go to another node,
possibly after adding one cell at the right end and one cell at the left end of the region. In
the last case the head returns to the left end without changing the cells it passes, adds the
optional left cell there, and enters the new node. A node is existential or universal; this
applies to the choices of its transducer and to the choice of the outcome.

The file defines the acceptance of a region from a node (`Acc`) and a bound on the number of
steps of the Turing machine on all paths from a node (`Within`), both by recursion over round
trips, gives the rules for deterministic round trips, and turns a sweep program into a sweeping
machine and hence into an alternating Turing machine.
-/

namespace Lax238815Proofs.Alternation.SpaceInTime

open Lax238815.Machines

/-- What a node may do when its sweep reaches the right end of the region: accept, reject, or go
to the node `k` after adding the optional cells `growR` at the right end and `growL` at the left
end of the region. -/
inductive Outcome (Node Cell : Type) : Type
  | accept
  | reject
  | goto (k : Node) (growR growL : Option Cell)

/-- The region `y` with the optional cell `gl` added on the left and `gr` on the right. -/
def grow {C : Type} (gl gr : Option C) (y : List C) : List C :=
  gl.toList ++ y ++ gr.toList

/-- Adding no cell leaves the region unchanged. -/
@[simp] theorem grow_none {C : Type} (y : List C) : grow none none y = y := by
  simp [grow]

/-- A sweep program: finitely many cells and nodes, which nodes are universal (the others are
existential), the transducer of every node, the outcomes offered by every final state of the
transducer of a node, and the start node. -/
structure SweepProgram where
  /-- The contents a cell of the region may have. -/
  Cell : Type
  /-- The nodes of the control graph. -/
  Node : Type
  [finCell : Fintype Cell]
  [finNode : Fintype Node]
  /-- Whether a node is universal; otherwise it is existential. -/
  universal : Node → Bool
  /-- The transducer that a node applies to the region from left to right. -/
  trans : Node → Transducer Cell
  /-- The outcomes offered at the right end, depending on the final state of the transducer. -/
  next : (k : Node) → (trans k).S → List (Outcome Node Cell)
  /-- The start node. -/
  start : Node

attribute [instance] SweepProgram.finCell SweepProgram.finNode

namespace SweepProgram

variable (P : SweepProgram)

/-- `P.Runs k x s y`: the transducer of the node `k` can turn the region `x` into `y` and end
in the state `s`. -/
def Runs (k : P.Node) (x : List P.Cell) (s : (P.trans k).S) (y : List P.Cell) : Prop :=
  (P.trans k).Runs x s y

/-- `P.Acc k x`: the program accepts the region `x` from the node `k`. For an existential node
some run of its transducer and some outcome must be accepting or lead to an accepted node and
region; for a universal node all runs and all outcomes must. A universal node whose transducer
has no complete run on `x`, or whose final states offer no outcome, accepts, as a universal
configuration without successors does. In `exGoto` and `all`, an outcome `.goto k' gr gl` adds
`gr` at the right end and `gl` at the left end, so the new region is `grow gl gr y`. -/
inductive Acc : P.Node → List P.Cell → Prop
  | exAccept {k : P.Node} {x y : List P.Cell} {s : (P.trans k).S} :
      P.universal k = false → P.Runs k x s y → .accept ∈ P.next k s → Acc k x
  | exGoto {k k' : P.Node} {x y : List P.Cell} {s : (P.trans k).S} {gr gl : Option P.Cell} :
      P.universal k = false → P.Runs k x s y → .goto k' gr gl ∈ P.next k s →
      Acc k' (grow gl gr y) → Acc k x
  | all {k : P.Node} {x : List P.Cell} :
      P.universal k = true →
      (∀ (s : (P.trans k).S) (y : List P.Cell), P.Runs k x s y → .reject ∉ P.next k s) →
      (∀ (s : (P.trans k).S) (y : List P.Cell) (k' : P.Node) (gr gl : Option P.Cell),
        P.Runs k x s y → .goto k' gr gl ∈ P.next k s → Acc k' (grow gl gr y)) →
      Acc k x

/-- The outcome `o`, taken with the region `y` at the right end, leads to acceptance. -/
def Good (o : Outcome P.Node P.Cell) (y : List P.Cell) : Prop :=
  match o with
  | .accept => True
  | .reject => False
  | .goto k gr gl => P.Acc k (grow gl gr y)

variable {P}

/-- Acceptance from an existential node, unfolded by one round trip. -/
theorem acc_iff_exists {k : P.Node} {x : List P.Cell} (hk : P.universal k = false) :
    P.Acc k x ↔ ∃ s y, P.Runs k x s y ∧ ∃ o ∈ P.next k s, P.Good o y := by
  constructor
  · intro h
    cases h with
    | exAccept _ hr ho => exact ⟨_, _, hr, _, ho, trivial⟩
    | exGoto _ hr ho ha => exact ⟨_, _, hr, _, ho, ha⟩
    | all hk' => rw [hk] at hk'; cases hk'
  · rintro ⟨s, y, hr, o, ho, hg⟩
    cases o with
    | accept => exact .exAccept hk hr ho
    | reject => exact hg.elim
    | goto k' gr gl => exact .exGoto hk hr ho hg

/-- Acceptance from a universal node, unfolded by one round trip. -/
theorem acc_iff_forall {k : P.Node} {x : List P.Cell} (hk : P.universal k = true) :
    P.Acc k x ↔ ∀ s y, P.Runs k x s y → ∀ o ∈ P.next k s, P.Good o y := by
  constructor
  · intro h
    cases h with
    | exAccept hk' => rw [hk] at hk'; cases hk'
    | exGoto hk' => rw [hk] at hk'; cases hk'
    | all _ h₁ h₂ =>
      intro s y hr o ho
      cases o with
      | accept => trivial
      | reject => exact h₁ s y hr ho
      | goto k' gr gl => exact h₂ s y k' gr gl hr ho
  · intro h
    exact .all hk (fun s y hr ho => h s y hr _ ho) (fun s y k' gr gl hr ho => h s y hr _ ho)

variable (P)

/-- `P.Within t k x`: the bound `t` covers every round trip from the node `k` on the region `x`,
each round trip on a region of `m` cells being charged `2m + 5` steps and a sweep that ends by
halting `m + 1` steps. By `toSweeper_timeBounded` it implies that every computation path of the
machine from the start of this round trip has at most `t` steps. -/
inductive Within : ℕ → P.Node → List P.Cell → Prop
  | intro {t : ℕ} {k : P.Node} {x : List P.Cell} :
      x.length + 1 ≤ t →
      (∀ (s : (P.trans k).S) (y : List P.Cell) (k' : P.Node) (gr gl : Option P.Cell),
        P.Runs k x s y → .goto k' gr gl ∈ P.next k s → 2 * x.length + 5 ≤ t) →
      (∀ (s : (P.trans k).S) (y : List P.Cell) (k' : P.Node) (gr gl : Option P.Cell),
        P.Runs k x s y → .goto k' gr gl ∈ P.next k s →
          Within (t - (2 * x.length + 5)) k' (grow gl gr y)) →
      Within t k x

variable {P}

/-- The time bound, unfolded by one round trip. -/
theorem within_iff {t : ℕ} {k : P.Node} {x : List P.Cell} :
    P.Within t k x ↔ x.length + 1 ≤ t ∧
      ∀ (s : (P.trans k).S) (y : List P.Cell) (k' : P.Node) (gr gl : Option P.Cell),
        P.Runs k x s y → .goto k' gr gl ∈ P.next k s →
          2 * x.length + 5 ≤ t ∧ P.Within (t - (2 * x.length + 5)) k' (grow gl gr y) := by
  constructor
  · rintro ⟨h₀, h₁, h₂⟩
    exact ⟨h₀, fun s y k' gr gl hr ho => ⟨h₁ s y k' gr gl hr ho, h₂ s y k' gr gl hr ho⟩⟩
  · rintro ⟨h₀, h⟩
    exact .intro h₀ (fun s y k' gr gl hr ho => (h s y k' gr gl hr ho).1)
      (fun s y k' gr gl hr ho => (h s y k' gr gl hr ho).2)

/-- A time bound may be enlarged. -/
theorem Within.mono {t t' : ℕ} {k : P.Node} {x : List P.Cell} (h : P.Within t k x)
    (ht : t ≤ t') : P.Within t' k x := by
  induction h generalizing t' with
  | intro h₀ h₁ _ ih =>
    exact .intro (h₀.trans ht) (fun s y k' gr gl hr ho => (h₁ s y k' gr gl hr ho).trans ht)
      (fun s y k' gr gl hr ho => ih s y k' gr gl hr ho (Nat.sub_le_sub_right ht _))

/-- The time bound of a round trip all of whose continuations are bounded by `t`. -/
theorem within_of_forall {t : ℕ} {k : P.Node} {x : List P.Cell}
    (h : ∀ (s : (P.trans k).S) (y : List P.Cell) (k' : P.Node) (gr gl : Option P.Cell),
      P.Runs k x s y → .goto k' gr gl ∈ P.next k s → P.Within t k' (grow gl gr y)) :
    P.Within (2 * x.length + 5 + t) k x :=
  within_iff.mpr ⟨by omega, fun s y k' gr gl hr ho =>
    ⟨by omega, (h s y k' gr gl hr ho).mono (by omega)⟩⟩

variable (P)

/-- `P.DetStep k x k' x'`: the round trip of the node `k` on the region `x` is deterministic
and leads to the node `k'` with the region `x'`: the transducer has exactly one run, and its
final state offers the single outcome of going to `k'`. -/
def DetStep (k : P.Node) (x : List P.Cell) (k' : P.Node) (x' : List P.Cell) : Prop :=
  ∃ (s : (P.trans k).S) (y : List P.Cell) (gr gl : Option P.Cell),
    P.Runs k x s y ∧ (∀ s' y', P.Runs k x s' y' → s' = s ∧ y' = y) ∧
      P.next k s = [.goto k' gr gl] ∧ x' = grow gl gr y

/-- `P.DetReach t k x k' x'`: deterministic round trips lead from the node `k` with the region
`x` to the node `k'` with the region `x'`; the number `t` is the sum of the bounds `2m + 5` of
the round trips, where `m` is the length of the region at the start of a round trip. -/
inductive DetReach : ℕ → P.Node → List P.Cell → P.Node → List P.Cell → Prop
  | refl (k : P.Node) (x : List P.Cell) : DetReach 0 k x k x
  | head {t : ℕ} {k k' k'' : P.Node} {x x' x'' : List P.Cell} :
      P.DetStep k x k' x' → DetReach t k' x' k'' x'' →
      DetReach (2 * x.length + 5 + t) k x k'' x''

variable {P}

/-- A deterministic round trip does not change acceptance. -/
theorem DetStep.acc_iff {k k' : P.Node} {x x' : List P.Cell} (h : P.DetStep k x k' x') :
    P.Acc k x ↔ P.Acc k' x' := by
  obtain ⟨s, y, gr, gl, hr, hu, hn, rfl⟩ := h
  cases hk : P.universal k
  · rw [acc_iff_exists hk]
    constructor
    · rintro ⟨s', y', hr', o, ho, hg⟩
      obtain ⟨rfl, rfl⟩ := hu s' y' hr'
      rw [hn, List.mem_singleton] at ho
      subst ho
      exact hg
    · intro ha
      exact ⟨s, y, hr, .goto k' gr gl, by rw [hn]; exact List.mem_singleton_self _, ha⟩
  · rw [acc_iff_forall hk]
    constructor
    · intro h
      exact h s y hr _ (by rw [hn]; exact List.mem_singleton_self _)
    · intro ha s' y' hr' o ho
      obtain ⟨rfl, rfl⟩ := hu s' y' hr'
      rw [hn, List.mem_singleton] at ho
      subst ho
      exact ha

/-- Deterministic round trips do not change acceptance. -/
theorem DetReach.acc_iff {t : ℕ} {k k' : P.Node} {x x' : List P.Cell}
    (h : P.DetReach t k x k' x') : P.Acc k x ↔ P.Acc k' x' := by
  induction h with
  | refl => rfl
  | head hs _ ih => exact hs.acc_iff.trans ih

/-- The time bound across a deterministic round trip. -/
theorem DetStep.within {t : ℕ} {k k' : P.Node} {x x' : List P.Cell} (h : P.DetStep k x k' x')
    (ht : P.Within t k' x') : P.Within (2 * x.length + 5 + t) k x := by
  obtain ⟨s, y, gr, gl, hr, hu, hn, rfl⟩ := h
  refine within_of_forall fun s' y' k'' gr' gl' hr' ho => ?_
  obtain ⟨rfl, rfl⟩ := hu s' y' hr'
  rw [hn, List.mem_singleton] at ho
  cases ho
  exact ht

/-- The time bound across deterministic round trips. -/
theorem DetReach.within {c t : ℕ} {k k' : P.Node} {x x' : List P.Cell}
    (h : P.DetReach c k x k' x') (ht : P.Within t k' x') : P.Within (c + t) k x := by
  induction h with
  | refl => simpa using ht
  | head hs _ ih => simpa [Nat.add_assoc] using hs.within (ih ht)

/-- Deterministic round trips compose; their bounds add up. -/
theorem DetReach.trans {c₁ c₂ : ℕ} {k k' k'' : P.Node} {x x' x'' : List P.Cell}
    (h₁ : P.DetReach c₁ k x k' x') (h₂ : P.DetReach c₂ k' x' k'' x'') :
    P.DetReach (c₁ + c₂) k x k'' x'' := by
  induction h₁ with
  | refl => simpa using h₂
  | head hs _ ih => simpa [Nat.add_assoc] using DetReach.head hs (ih h₂)

/-- One deterministic round trip. -/
theorem DetStep.detReach {k k' : P.Node} {x x' : List P.Cell} (h : P.DetStep k x k' x') :
    P.DetReach (2 * x.length + 5) k x k' x' := by
  simpa using DetReach.head h (.refl k' x')

/-! ### The sweeping machine of a sweep program -/

variable (P)

/-- The states of the sweeping machine of a sweep program: a node with a state of its
transducer (during the sweep to the right); a node to be entered with the optional cell to be
added at the left end (during the return sweep); or a halting state, accepting for `true`. -/
abbrev FState : Type :=
  (Σ k : P.Node, (P.trans k).S) ⊕ (P.Node × Option P.Cell) ⊕ Bool

/-- The action at the right end that realises an outcome. -/
def outAction : Outcome P.Node P.Cell → P.FState × Option P.Cell
  | .accept => (.inr (.inr true), none)
  | .reject => (.inr (.inr false), none)
  | .goto k gr gl => (.inr (.inl (k, gl)), gr)

/-- The sweeping machine of a sweep program. During the sweep to the right it follows the
transducer of the node; at the right end it chooses an outcome; during the return sweep it
leaves the cells unchanged; at the left end it enters the new node. -/
@[reducible] def toSweeper : Sweeper where
  Cell := P.Cell
  State := P.FState
  kind
    | .inl ⟨k, _⟩ => if P.universal k then .universal else .existential
    | .inr (.inl _) => .existential
    | .inr (.inr b) => if b then .accepting else .rejecting
  start := .inl ⟨P.start, (P.trans P.start).init⟩
  onCell
    | .inl ⟨k, s⟩, c => {p | ∃ s' c', (s', c') ∈ (P.trans k).step s c ∧ p = (.inl ⟨k, s'⟩, c')}
    | .inr (.inl b), c => {(.inr (.inl b), c)}
    | .inr (.inr _), _ => ∅
  onMark
    | .inl ⟨k, s⟩ => {p | ∃ o ∈ P.next k s, p = P.outAction o}
    | .inr (.inl (k, gl)) => {(.inl ⟨k, (P.trans k).init⟩, gl)}
    | .inr (.inr _) => ∅

/-- The configuration of the sweeping machine at the start of the round trip of the node `k`
on the region `x`. -/
def entry (k : P.Node) (x : List P.Cell) : P.toSweeper.Cfg :=
  ⟨.inl ⟨k, (P.trans k).init⟩, [], x⟩

variable {P}

/-! #### The actions of the sweeping machine -/

/-- The states of the forward sweeps do not halt. -/
theorem not_halting_inl (q : Σ k : P.Node, (P.trans k).S) :
    ¬ P.toSweeper.Halting (.inl q) := by
  obtain ⟨k, s⟩ := q
  change ¬ ((if P.universal k then StateKind.universal else StateKind.existential) = .accepting ∨
    (if P.universal k then StateKind.universal else StateKind.existential) = .rejecting)
  cases P.universal k <;> simp

/-- The states of the return sweeps do not halt. -/
theorem not_halting_back (q : P.Node × Option P.Cell) :
    ¬ P.toSweeper.Halting (.inr (.inl q)) := by
  change ¬ (StateKind.existential = .accepting ∨ StateKind.existential = .rejecting)
  simp

/-- The two verdict states halt. -/
theorem halting_halt (v : Bool) : P.toSweeper.Halting (.inr (.inr v)) := by
  change (if v then StateKind.accepting else StateKind.rejecting) = .accepting ∨
    (if v then StateKind.accepting else StateKind.rejecting) = .rejecting
  cases v <;> simp

/-- The actions during the sweep to the right: a step of the transducer. -/
theorem step_run_cons {n : ℕ} {k : P.Node} {s : (P.trans k).S} {b a : List P.Cell} {c : P.Cell}
    {κ : P.toSweeper.Cfg} :
    P.toSweeper.Step n ⟨.inl ⟨k, s⟩, b, c :: a⟩ κ ↔
      n = 1 ∧ ∃ s' c', (s', c') ∈ (P.trans k).step s c ∧ κ = ⟨.inl ⟨k, s'⟩, c' :: b, a⟩ := by
  constructor
  · intro h
    cases h with
    | cell _ hm =>
      obtain ⟨s', c', hm', heq⟩ := hm
      cases heq
      exact ⟨rfl, _, _, hm', rfl⟩
  · rintro ⟨rfl, s', c', hm, rfl⟩
    exact Sweeper.Step.cell (not_halting_inl _) ⟨s', c', hm, rfl⟩

/-- The configuration that an outcome leads to at the right end, and the cost of the action. -/
def afterOutcome (b : List P.Cell) : Outcome P.Node P.Cell → ℕ × P.toSweeper.Cfg
  | .accept => (1, ⟨.inr (.inr true), [], b⟩)
  | .reject => (1, ⟨.inr (.inr false), [], b⟩)
  | .goto k gr gl => (1 + gr.toList.length, ⟨.inr (.inl (k, gl)), [], gr.toList ++ b⟩)

/-- The actions at the right end: the choice of an outcome. -/
theorem step_run_nil {n : ℕ} {k : P.Node} {s : (P.trans k).S} {b : List P.Cell}
    {κ : P.toSweeper.Cfg} :
    P.toSweeper.Step n ⟨.inl ⟨k, s⟩, b, []⟩ κ ↔ ∃ o ∈ P.next k s, (n, κ) = afterOutcome b o := by
  constructor
  · intro h
    cases h with
    | turn _ hm =>
      obtain ⟨o, ho, heq⟩ := hm
      refine ⟨o, ho, ?_⟩
      cases o with
      | accept => cases heq; rfl
      | reject => cases heq; rfl
      | goto k' gr gl => cases heq; rfl
    | grow _ hm =>
      obtain ⟨o, ho, heq⟩ := hm
      refine ⟨o, ho, ?_⟩
      cases o with
      | accept => cases heq
      | reject => cases heq
      | goto k' gr gl => cases heq; rfl
  · rintro ⟨o, ho, heq⟩
    cases o with
    | accept =>
      cases heq
      exact Sweeper.Step.turn (not_halting_inl _) ⟨_, ho, rfl⟩
    | reject =>
      cases heq
      exact Sweeper.Step.turn (not_halting_inl _) ⟨_, ho, rfl⟩
    | goto k' gr gl =>
      cases gr with
      | none =>
        cases heq
        exact Sweeper.Step.turn (not_halting_inl _) ⟨_, ho, rfl⟩
      | some g =>
        cases heq
        exact Sweeper.Step.grow (not_halting_inl _) ⟨_, ho, rfl⟩

/-- The actions during the return sweep: the cell is left unchanged. -/
theorem step_back_cons {n : ℕ} {q : P.Node × Option P.Cell} {b a : List P.Cell} {c : P.Cell}
    {κ : P.toSweeper.Cfg} :
    P.toSweeper.Step n ⟨.inr (.inl q), b, c :: a⟩ κ ↔
      n = 1 ∧ κ = ⟨.inr (.inl q), c :: b, a⟩ := by
  constructor
  · intro h
    cases h with
    | cell _ hm =>
      cases hm
      exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact Sweeper.Step.cell (not_halting_back _) rfl

/-- The action at the left end: the new node is entered, after the optional new cell. -/
theorem step_back_nil {n : ℕ} {k : P.Node} {gl : Option P.Cell} {b : List P.Cell}
    {κ : P.toSweeper.Cfg} :
    P.toSweeper.Step n ⟨.inr (.inl (k, gl)), b, []⟩ κ ↔
      n = 1 + gl.toList.length ∧ κ = P.entry k (gl.toList ++ b) := by
  constructor
  · intro h
    cases h with
    | turn _ hm =>
      cases hm
      exact ⟨rfl, rfl⟩
    | grow _ hm =>
      cases hm
      exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    cases gl with
    | none => exact Sweeper.Step.turn (not_halting_back _) rfl
    | some g => exact Sweeper.Step.grow (not_halting_back _) rfl

/-- No action is possible in a halting state. -/
theorem not_step_halt {n : ℕ} {v : Bool} {b a : List P.Cell} {κ : P.toSweeper.Cfg} :
    ¬ P.toSweeper.Step n ⟨.inr (.inr v), b, a⟩ κ := by
  intro h
  cases h with
  | cell hh => exact hh (halting_halt v)
  | turn hh => exact hh (halting_halt v)
  | grow hh => exact hh (halting_halt v)

/-- A state of the forward sweep of a node is universal or existential as the node is. -/
theorem kind_run (k : P.Node) (s : (P.trans k).S) :
    P.toSweeper.kind (.inl ⟨k, s⟩) =
      if P.universal k then StateKind.universal else StateKind.existential := rfl

/-- The states of the return sweeps are existential. -/
theorem kind_back (q : P.Node × Option P.Cell) :
    P.toSweeper.kind (.inr (.inl q)) = StateKind.existential := rfl

/-- The verdict states are accepting and rejecting. -/
theorem kind_halt (v : Bool) :
    P.toSweeper.kind (.inr (.inr v)) =
      if v then StateKind.accepting else StateKind.rejecting := rfl

/-! #### Acceptance -/

/-- What acceptance of a configuration of the sweeping machine means for the sweep program:
in the middle of a sweep to the right, the rest of the round trip leads to acceptance; during
the return sweep, the program accepts from the node to be entered; in a halting state, the
state is the accepting one. -/
def Meaning (P : SweepProgram) (κ : P.toSweeper.Cfg) : Prop :=
  match κ with
  | ⟨.inl ⟨k, s⟩, b, a⟩ =>
    if P.universal k then
      ∀ s' y, (P.trans k).Run s a s' y → ∀ o ∈ P.next k s', P.Good o (b.reverse ++ y)
    else ∃ s' y, (P.trans k).Run s a s' y ∧ ∃ o ∈ P.next k s', P.Good o (b.reverse ++ y)
  | ⟨.inr (.inl (k, gl)), b, a⟩ => P.Acc k (gl.toList ++ (a.reverse ++ b))
  | ⟨.inr (.inr v), _, _⟩ => v = true

/-- The meaning of the configuration at the start of the round trip of a node is acceptance from
this node. -/
theorem meaning_entry (k : P.Node) (x : List P.Cell) : P.Meaning (P.entry k x) ↔ P.Acc k x := by
  cases hk : P.universal k
  · rw [acc_iff_exists hk]
    simp [Meaning, entry, hk, Runs, Transducer.Runs]
  · rw [acc_iff_forall hk]
    simp [Meaning, entry, hk, Runs, Transducer.Runs]

/-- The meaning of the configuration that follows an outcome at the right end is that the outcome
leads to acceptance. -/
theorem meaning_afterOutcome (b : List P.Cell) (o : Outcome P.Node P.Cell) :
    P.Meaning (afterOutcome b o).2 ↔ P.Good o b.reverse := by
  cases o with
  | accept => simp [afterOutcome, Meaning, Good]
  | reject => simp [afterOutcome, Meaning, Good]
  | goto k gr gl => cases gr <;> simp [afterOutcome, Meaning, Good, grow]

/-- Every accepting configuration of the sweeping machine has a true meaning. -/
theorem meaning_of_accepting {κ : P.toSweeper.Cfg} (h : P.toSweeper.Accepting κ) :
    P.Meaning κ := by
  induction h with
  | accepting κ hk =>
    obtain ⟨q | q | v, b, a⟩ := κ
    · obtain ⟨k, s⟩ := q
      rw [kind_run] at hk
      cases hu : P.universal k <;> simp [hu] at hk
    · rw [kind_back] at hk
      cases hk
    · rw [kind_halt] at hk
      cases v
      · simp at hk
      · rfl
  | existential κ κ' n hk hs _ ih =>
    obtain ⟨q | q | v, b, a⟩ := κ
    · obtain ⟨k, s⟩ := q
      rw [kind_run] at hk
      have hu : P.universal k = false := by
        cases hu : P.universal k
        · rfl
        · simp [hu] at hk
      cases a with
      | nil =>
        obtain ⟨o, ho, heq⟩ := step_run_nil.mp hs
        have h₁ : P.Good o b.reverse := by
          rw [← meaning_afterOutcome, ← heq]
          exact ih
        simp only [Meaning, hu, Bool.false_eq_true, if_false]
        exact ⟨s, [], .nil s, o, ho, by simpa using h₁⟩
      | cons c a =>
        obtain ⟨-, s', c', hm, rfl⟩ := step_run_cons.mp hs
        simp only [Meaning, hu, Bool.false_eq_true, if_false] at ih ⊢
        obtain ⟨s'', y, hr, o, ho, hg⟩ := ih
        exact ⟨s'', c' :: y, .cons hm hr, o, ho, by simpa using hg⟩
    · obtain ⟨k, gl⟩ := q
      cases a with
      | nil =>
        obtain ⟨-, rfl⟩ := step_back_nil.mp hs
        simpa [Meaning] using (meaning_entry _ _).mp ih
      | cons c a =>
        obtain ⟨-, rfl⟩ := step_back_cons.mp hs
        simpa [Meaning] using ih
    · exact (not_step_halt hs).elim
  | universal κ hk _ ih =>
    obtain ⟨q | q | v, b, a⟩ := κ
    · obtain ⟨k, s⟩ := q
      rw [kind_run] at hk
      have hu : P.universal k = true := by
        cases hu : P.universal k
        · simp [hu] at hk
        · rfl
      simp only [Meaning, hu, if_true]
      intro s' y hr o ho
      cases a with
      | nil =>
        obtain ⟨rfl, rfl⟩ := Transducer.run_nil_iff.mp hr
        have h₁ := ih _ _ (step_run_nil.mpr ⟨o, ho, rfl⟩)
        simpa using (meaning_afterOutcome b o).mp h₁
      | cons c a =>
        obtain ⟨s₁, c', y', hm, hr', rfl⟩ := Transducer.run_cons_iff.mp hr
        have h₁ := ih _ _ (step_run_cons.mpr ⟨rfl, s₁, c', hm, rfl⟩)
        simp only [Meaning, hu, if_true] at h₁
        simpa using h₁ s' y' hr' o ho
    · rw [kind_back] at hk
      cases hk
    · rw [kind_halt] at hk
      cases v <;> simp at hk

/-- The return sweep leads to the entry of the new node. -/
theorem accepting_back {k : P.Node} {gl : Option P.Cell} (a b : List P.Cell)
    (h : P.toSweeper.Accepting (P.entry k (gl.toList ++ (a.reverse ++ b)))) :
    P.toSweeper.Accepting ⟨.inr (.inl (k, gl)), b, a⟩ := by
  induction a generalizing b with
  | nil =>
    exact .existential _ _ _ (kind_back _) (step_back_nil.mpr ⟨rfl, rfl⟩) (by simpa using h)
  | cons c a ih =>
    exact .existential _ _ _ (kind_back _) (step_back_cons.mpr ⟨rfl, rfl⟩)
      (ih (c :: b) (by simpa using h))

/-- The configuration after an outcome is accepting if the outcome is good, given that
acceptance of the program implies acceptance of the machine for the nodes that follow. -/
theorem accepting_afterOutcome (b : List P.Cell) (o : Outcome P.Node P.Cell)
    (h : match o with
      | .accept => True
      | .reject => False
      | .goto k gr gl => P.toSweeper.Accepting (P.entry k (grow gl gr b.reverse))) :
    P.toSweeper.Accepting (afterOutcome b o).2 := by
  cases o with
  | accept => exact .accepting _ (by simp [afterOutcome])
  | reject => exact h.elim
  | goto k gr gl =>
    refine accepting_back _ _ ?_
    cases gr <;> simpa [afterOutcome, grow] using h

/-- If the program accepts a region from a node, the sweeping machine accepts from the start of
the round trip of this node. -/
theorem accepting_of_acc {k : P.Node} {x : List P.Cell} (h : P.Acc k x) :
    P.toSweeper.Accepting (P.entry k x) := by
  induction h with
  | @exAccept k x y s hk hr ho =>
    have key : ∀ (a : List P.Cell) (s₀ : (P.trans k).S) (b y : List P.Cell),
        (P.trans k).Run s₀ a s y → P.toSweeper.Accepting ⟨.inl ⟨k, s₀⟩, b, a⟩ := by
      intro a
      induction a with
      | nil =>
        intro s₀ b y hr
        obtain ⟨rfl, rfl⟩ := Transducer.run_nil_iff.mp hr
        exact .existential _ _ _ (by simp [hk]) (step_run_nil.mpr ⟨_, ho, rfl⟩)
          (accepting_afterOutcome b .accept trivial)
      | cons c a ih =>
        intro s₀ b y hr
        obtain ⟨s₁, c', y', hm, hr', rfl⟩ := Transducer.run_cons_iff.mp hr
        exact .existential _ _ _ (by simp [hk])
          (step_run_cons.mpr ⟨rfl, s₁, c', hm, rfl⟩) (ih s₁ _ y' hr')
    exact key x _ [] y hr
  | @exGoto k k' x y s gr gl hk hr ho _ ih =>
    have key : ∀ (a : List P.Cell) (s₀ : (P.trans k).S) (b y' : List P.Cell),
        (P.trans k).Run s₀ a s y' → b.reverse ++ y' = y →
        P.toSweeper.Accepting ⟨.inl ⟨k, s₀⟩, b, a⟩ := by
      intro a
      induction a with
      | nil =>
        intro s₀ b y' hr hy
        obtain ⟨rfl, rfl⟩ := Transducer.run_nil_iff.mp hr
        refine .existential _ _ _ (by simp [hk]) (step_run_nil.mpr ⟨_, ho, rfl⟩)
          (accepting_afterOutcome b (.goto k' gr gl) ?_)
        have : b.reverse = y := by simpa using hy
        simpa [this] using ih
      | cons c a ih' =>
        intro s₀ b y' hr hy
        obtain ⟨s₁, c', y'', hm, hr', rfl⟩ := Transducer.run_cons_iff.mp hr
        exact .existential _ _ _ (by simp [hk])
          (step_run_cons.mpr ⟨rfl, s₁, c', hm, rfl⟩) (ih' s₁ _ y'' hr' (by simpa using hy))
    exact key x _ [] y hr (by simp)
  | @all k x hk h₁ _ ih =>
    have key : ∀ (a : List P.Cell) (s₀ : (P.trans k).S) (b : List P.Cell),
        (∀ s y', (P.trans k).Run s₀ a s y' → P.Runs k x s (b.reverse ++ y')) →
        P.toSweeper.Accepting ⟨.inl ⟨k, s₀⟩, b, a⟩ := by
      intro a
      induction a with
      | nil =>
        intro s₀ b hrun
        have hr := hrun s₀ [] (.nil _)
        refine .universal _ (by simp [hk]) fun n κ hs => ?_
        obtain ⟨o, ho, heq⟩ := step_run_nil.mp hs
        obtain rfl : κ = (afterOutcome b o).2 := congrArg Prod.snd heq
        refine accepting_afterOutcome b o ?_
        cases o with
        | accept => trivial
        | reject => exact h₁ _ _ hr ho
        | goto k' gr gl => simpa using ih _ _ k' gr gl hr ho
      | cons c a ih' =>
        intro s₀ b hrun
        refine .universal _ (by simp [hk]) fun n κ hs => ?_
        obtain ⟨-, s₁, c', hm, rfl⟩ := step_run_cons.mp hs
        refine ih' s₁ _ fun s y' hr' => ?_
        simpa using hrun s (c' :: y') (.cons hm hr')
    exact key x _ [] fun s y' hr => by simpa [Runs, Transducer.Runs] using hr

variable (P)

/-- The sweeping machine accepts from the start of a round trip exactly when the sweep program
accepts from the node. -/
theorem toSweeper_accepting_iff (k : P.Node) (x : List P.Cell) :
    P.toSweeper.Accepting (P.entry k x) ↔ P.Acc k x :=
  ⟨fun h => (meaning_entry k x).mp (meaning_of_accepting h), accepting_of_acc⟩

variable {P}

/-! #### Time -/

/-- From a verdict state the sweeping machine makes no step. -/
theorem timeBounded_halt (v : Bool) (b a : List P.Cell) :
    P.toSweeper.TimeBounded 0 ⟨.inr (.inr v), b, a⟩ :=
  Sweeper.timeBounded_of_forall_step fun _ _ hs => (not_step_halt hs).elim

/-- The return sweep over the cells `a` takes one step for every cell and at most two steps
at the left end. -/
theorem timeBounded_back {k : P.Node} {gl : Option P.Cell} {t : ℕ} (a b : List P.Cell)
    (h : P.toSweeper.TimeBounded t (P.entry k (gl.toList ++ (a.reverse ++ b)))) :
    P.toSweeper.TimeBounded (a.length + 2 + t) ⟨.inr (.inl (k, gl)), b, a⟩ := by
  induction a generalizing b with
  | nil =>
    refine Sweeper.timeBounded_of_forall_step fun m κ hs => ?_
    obtain ⟨rfl, rfl⟩ := step_back_nil.mp hs
    refine ⟨t, by simpa using h, ?_⟩
    cases gl <;> simp
  | cons c a ih =>
    refine Sweeper.timeBounded_of_forall_step fun m κ hs => ?_
    obtain ⟨rfl, rfl⟩ := step_back_cons.mp hs
    exact ⟨_, ih (c :: b) (by simpa using h), by simp; omega⟩

/-- The sweep to the right from the middle of a region: if every continuation after an outcome
that goes on is bounded, so is the configuration. -/
theorem timeBounded_run {k : P.Node} (a : List P.Cell) (s : (P.trans k).S) (b : List P.Cell)
    (t : ℕ) (h₀ : a.length + 1 ≤ t)
    (h : ∀ (s' : (P.trans k).S) (y : List P.Cell) (k' : P.Node) (gr gl : Option P.Cell),
      (P.trans k).Run s a s' y → .goto k' gr gl ∈ P.next k s' →
        ∃ t', P.toSweeper.TimeBounded t' (P.entry k' (grow gl gr (b.reverse ++ y))) ∧
          a.length + (b.length + a.length) + 5 + t' ≤ t) :
    P.toSweeper.TimeBounded t ⟨.inl ⟨k, s⟩, b, a⟩ := by
  induction a generalizing s b t with
  | nil =>
    refine Sweeper.timeBounded_of_forall_step fun m κ hs => ?_
    obtain ⟨o, ho, heq⟩ := step_run_nil.mp hs
    cases o with
    | accept =>
      cases heq
      exact ⟨0, timeBounded_halt _ _ _, by simpa using h₀⟩
    | reject =>
      cases heq
      exact ⟨0, timeBounded_halt _ _ _, by simpa using h₀⟩
    | goto k' gr gl =>
      cases heq
      obtain ⟨t', ht', hle⟩ := h s [] k' gr gl (.nil _) ho
      refine ⟨_, timeBounded_back (gr.toList ++ b) [] (t := t') ?_, ?_⟩
      · cases gr <;> simpa [grow] using ht'
      · cases gr <;> simp at hle ⊢ <;> omega
  | cons c a ih =>
    refine Sweeper.timeBounded_of_forall_step fun m κ hs => ?_
    obtain ⟨rfl, s₁, c', hm, rfl⟩ := step_run_cons.mp hs
    refine ⟨t - 1, ih s₁ (c' :: b) (t - 1) (by simp at h₀; omega) ?_, by simp at h₀; omega⟩
    intro s' y k' gr gl hr ho
    obtain ⟨t', ht', hle⟩ := h s' (c' :: y) k' gr gl (.cons hm hr) ho
    exact ⟨t', by simpa using ht', by simp at hle ⊢; omega⟩

variable (P)

/-- A time bound of the sweep program bounds the weighted paths of the sweeping machine. -/
theorem toSweeper_timeBounded {t : ℕ} {k : P.Node} {x : List P.Cell} (h : P.Within t k x) :
    P.toSweeper.TimeBounded t (P.entry k x) := by
  induction h with
  | @intro t k x h₀ h₁ _ ih =>
    refine timeBounded_run x _ [] t h₀ fun s' y k' gr gl hr ho => ?_
    exact ⟨_, by simpa using ih s' y k' gr gl hr ho, by
      have := h₁ s' y k' gr gl hr ho
      simp
      omega⟩

/-! ### The Turing machine of a sweep program -/

/-- The alternating Turing machine of a sweep program. -/
noncomputable def toATM : ATM := P.toSweeper.toATM

/-- The letter of the Turing machine that stands for a cell. -/
noncomputable def letter (c : P.Cell) : P.toATM.Letter := P.toSweeper.cellLetter c

/-- The region of an input word of the Turing machine: its longest blank-free prefix. -/
noncomputable def region (u : List P.toATM.Letter) : List P.Cell := P.toSweeper.region u

/-- The Turing machine accepts a word exactly when the sweep program accepts the region of
the word from the start node. -/
theorem toATM_accepts_iff (u : List P.toATM.Letter) :
    P.toATM.Accepts u ↔ P.Acc P.start (P.region u) :=
  (P.toSweeper.toATM_accepts_iff u).trans (P.toSweeper_accepting_iff P.start _)

/-- The Turing machine accepts a word of cell letters exactly when the sweep program accepts
the list of these cells from the start node. -/
theorem toATM_accepts_map_iff (x : List P.Cell) :
    P.toATM.Accepts (x.map P.letter) ↔ P.Acc P.start x := by
  rw [toATM_accepts_iff]
  exact iff_of_eq (congrArg _ (P.toSweeper.region_map_cellLetter x))

/-- If the sweep program is bounded by `f m` on every region of `m` cells and `f` is monotone,
then the Turing machine works in time `f`. -/
theorem toATM_worksInTime (f : ℕ → ℕ) (hf : Monotone f)
    (h : ∀ x : List P.Cell, P.Within (f x.length) P.start x) : P.toATM.WorksInTime f := by
  intro u j κ hr
  have h₁ := P.toSweeper.toATM_reachIn_le u _ (P.toSweeper_timeBounded (h (P.region u))) j κ hr
  exact h₁.trans (hf (P.toSweeper.region_length_le u))

end SweepProgram

end Lax238815Proofs.Alternation.SpaceInTime
