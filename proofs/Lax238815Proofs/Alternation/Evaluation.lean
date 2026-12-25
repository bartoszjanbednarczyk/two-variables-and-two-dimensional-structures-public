import Lax238815.Machines
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic

/-!
# Evaluating an alternating machine whose computation paths are bounded

If all computation paths of an alternating machine from a configuration `c` have at most `n`
steps, then the computation tree below `c` is finite and acceptance of `c` is decided by
evaluating that tree: an accepting configuration has value true, a rejecting one false, an
existential one the disjunction and a universal one the conjunction of the values of its
successors. This file defines the evaluation `evalC` with `n` as fuel and proves that it
agrees with `ATM.Accepting` (`accepting_iff_evalC`). A machine that works in time `f` has all
paths from its initial configuration on `u` bounded by `f |u|` (`bounded_initial`).

The transitions applicable in a state reading a letter form a set; `transitions` lists them
without repetition, so that the successors can be visited one after another.
-/

namespace Lax238815Proofs.Alternation.TimeInSpace

open Lax238815.Machines

/-- Equality of directions is decidable. -/
scoped instance instDecidableEqDir : DecidableEq Dir := fun a b => by
  cases a <;> cases b <;>
    first
      | exact isTrue rfl
      | exact isFalse (by intro h; cases h)

/-- There are two directions. -/
scoped instance instFintypeDir : Fintype Dir :=
  ⟨{.left, .right}, by intro d; cases d <;> simp⟩

variable (M : ATM)

/-- The transitions applicable in the state `q` reading the letter `a`, listed without
repetition. -/
noncomputable def transitions (q : M.State) (a : M.Letter) : List M.Transition :=
  open Classical in (Finset.univ.filter fun t : M.Transition => t ∈ M.δ q a).toList

variable {M}

/-- The list `transitions M q a` contains exactly the transitions applicable in `q` reading `a`. -/
lemma mem_transitions {q : M.State} {a : M.Letter} {t : M.Transition} :
    t ∈ transitions M q a ↔ t ∈ M.δ q a := by
  simp [transitions]

/-- The list `transitions M q a` has no repetition. -/
lemma nodup_transitions (q : M.State) (a : M.Letter) : (transitions M q a).Nodup :=
  Finset.nodup_toList _

/-- The value of a halting state: true for an accepting state, false for a rejecting one;
no value for an existential or a universal state. -/
def haltValue : StateKind → Option Bool
  | .accepting => some true
  | .rejecting => some false
  | .existential => none
  | .universal => none

/-- A state is halting exactly if its kind has a value. -/
lemma halting_iff_haltValue (q : M.State) :
    M.Halting q ↔ (haltValue (M.kind q)).isSome = true := by
  unfold ATM.Halting
  cases M.kind q <;> simp [haltValue]

/-- The successors of a configuration with a non-halting state are the configurations
obtained by the listed transitions. -/
lemma step_iff {c c' : M.Config} (hc : haltValue (M.kind c.state) = none) :
    M.Step c c' ↔ ∃ t ∈ transitions M c.state c.scanned, c' = c.apply t := by
  have hn : ¬ M.Halting c.state := by
    rw [halting_iff_haltValue, hc]
    simp
  simp [ATM.Step, hn, mem_transitions]

variable (M)

/-- All computation paths from the configuration `c` have at most `n` steps. -/
def Bounded (n : ℕ) (c : M.Config) : Prop :=
  ∀ (j : ℕ) (c' : M.Config), M.ReachIn j c c' → j ≤ n

variable {M}

/-- A computation path can be extended by a step at its beginning. -/
lemma reachIn_head {j : ℕ} {c c' c'' : M.Config} (h : M.Step c c')
    (h' : M.ReachIn j c' c'') : M.ReachIn (j + 1) c c'' := by
  induction h' with
  | zero => exact .succ (.zero c) h
  | succ _ hs ih => exact .succ (ih h) hs

/-- A machine that works in time `f` has all paths from its initial configuration on `u`
bounded by `f |u|`. -/
lemma bounded_initial {f : ℕ → ℕ} (hM : M.WorksInTime f) (u : List M.Letter) :
    Bounded M (f u.length) (M.initial u) :=
  fun j c h => hM u j c h

/-- If all paths from `c` have at most `n + 1` steps, then all paths from a successor of `c`
have at most `n` steps. -/
lemma Bounded.step {n : ℕ} {c c' : M.Config} (hb : Bounded M (n + 1) c) (h : M.Step c c') :
    Bounded M n c' := by
  intro j c'' hr
  have := hb (j + 1) c'' (reachIn_head h hr)
  omega

/-- If all paths from `c` have no step, then `c` has no successor. -/
lemma Bounded.not_step {c c' : M.Config} (hb : Bounded M 0 c) : ¬ M.Step c c' := by
  intro h
  have := hb 1 c' (.succ (.zero c) h)
  omega

/-- If all paths from `c` have no step and the state of `c` is not halting, then no transition
is applicable in `c`. -/
lemma Bounded.transitions_eq_nil {c : M.Config} (hb : Bounded M 0 c)
    (hc : haltValue (M.kind c.state) = none) : transitions M c.state c.scanned = [] := by
  rw [List.eq_nil_iff_forall_not_mem]
  intro t ht
  exact hb.not_step ((step_iff hc).mpr ⟨t, ht, rfl⟩)

variable (M)

/-- The value of the computation tree below the configuration `c`, cut at depth `n`: true
for an accepting state, false for a rejecting one, the disjunction over the successors for
an existential state and the conjunction over the successors for a universal state. At
depth `0` the configuration is taken to have no successor. -/
noncomputable def evalC : ℕ → M.Config → Bool
  | 0, c =>
    match M.kind c.state with
    | .accepting => true
    | .rejecting => false
    | .existential => false
    | .universal => true
  | n + 1, c =>
    match M.kind c.state with
    | .accepting => true
    | .rejecting => false
    | .existential => (transitions M c.state c.scanned).any fun t => evalC n (c.apply t)
    | .universal => (transitions M c.state c.scanned).all fun t => evalC n (c.apply t)

variable {M}

/-- A configuration is accepting exactly if its state is accepting, or existential with
an accepting successor, or universal with all successors accepting. -/
lemma accepting_iff (c : M.Config) :
    M.Accepting c ↔ M.kind c.state = .accepting ∨
      (M.kind c.state = .existential ∧ ∃ c', M.Step c c' ∧ M.Accepting c') ∨
      (M.kind c.state = .universal ∧ ∀ c', M.Step c c' → M.Accepting c') := by
  constructor
  · intro h
    cases h with
    | accepting _ hk => exact .inl hk
    | existential _ c' hk hs ha => exact .inr (.inl ⟨hk, c', hs, ha⟩)
    | universal _ hk ha => exact .inr (.inr ⟨hk, ha⟩)
  · rintro (hk | ⟨hk, c', hs, ha⟩ | ⟨hk, ha⟩)
    · exact .accepting c hk
    · exact .existential c c' hk hs ha
    · exact .universal c hk ha

/-- If all computation paths from `c` have at most `n` steps, then `c` is accepting exactly
if the evaluation of its computation tree to depth `n` gives true. -/
theorem accepting_iff_evalC (n : ℕ) (c : M.Config) (hb : Bounded M n c) :
    M.Accepting c ↔ evalC M n c = true := by
  induction n generalizing c with
  | zero =>
    rw [accepting_iff]
    have hn : ∀ c', ¬ M.Step c c' := fun c' => hb.not_step
    cases hk : M.kind c.state <;> simp [evalC, hk, hn]
  | succ n ih =>
    rw [accepting_iff]
    cases hk : M.kind c.state with
    | accepting => simp [evalC, hk]
    | rejecting => simp [evalC, hk]
    | existential =>
      have hv : haltValue (M.kind c.state) = none := by simp [hk, haltValue]
      simp only [evalC, hk, List.any_eq_true, reduceCtorEq, false_or, true_and, false_and,
        or_false]
      constructor
      · rintro ⟨c', hs, ha⟩
        obtain ⟨t, ht, rfl⟩ := (step_iff hv).mp hs
        exact ⟨t, ht, (ih _ (hb.step hs)).mp ha⟩
      · rintro ⟨t, ht, he⟩
        have hs : M.Step c (c.apply t) := (step_iff hv).mpr ⟨t, ht, rfl⟩
        exact ⟨_, hs, (ih _ (hb.step hs)).mpr he⟩
    | universal =>
      have hv : haltValue (M.kind c.state) = none := by simp [hk, haltValue]
      simp only [evalC, hk, List.all_eq_true, reduceCtorEq, false_or, true_and, false_and]
      constructor
      · intro h t ht
        have hs : M.Step c (c.apply t) := (step_iff hv).mpr ⟨t, ht, rfl⟩
        exact (ih _ (hb.step hs)).mp (h _ hs)
      · intro h c' hs
        obtain ⟨t, ht, rfl⟩ := (step_iff hv).mp hs
        exact (ih _ (hb.step hs)).mpr (h t ht)

/-- A machine that works in time `f` accepts `u` exactly if the evaluation of its computation
tree on `u` to depth `f |u|` gives true. -/
theorem accepts_iff_evalC {f : ℕ → ℕ} (hM : M.WorksInTime f) (u : List M.Letter) :
    M.Accepts u ↔ evalC M (f u.length) (M.initial u) = true :=
  accepting_iff_evalC _ _ (bounded_initial hM u)

end Lax238815Proofs.Alternation.TimeInSpace
