import Lax238815Proofs.TimeBridge.Doubling
import Lax434930Proofs.SavitchProofs.BinaryCounter

/-!
# The stack routines of the walk machine, by their effect

The copying, clearing and counting routines of the library lax-434930 come with executions
whose final data are written with updates of the whole store. For the walk machine it is more
convenient to know the state, the input head, the stack that a routine writes, and that all
other stacks are unchanged. This file restates the executions of the library in that form.
It also records the arithmetic of the binary counter that the loop of the walk machine needs,
and that a loop whose test fails does nothing. All lemmas are in the namespace
`Lax238815Proofs.SpaceBridge.Routines`.
-/

namespace Lax238815Proofs.SpaceBridge.Routines

open Lax434930.PolynomialTime Lax434930.SpaceMachines
open Lax434930Proofs Lax434930Proofs.SavitchProofs
open Lax434930Proofs.SavitchProofs.StackLanguage
open Lax434930Proofs.SavitchProofs.StackRoutines (Control)
open Lax434930Proofs.InclusionAux.ChoiceProofs
open scoped Classical

noncomputable section

variable {K Γ σ : Type}

/-- Copying the stack `src` to the stack `dst` with the empty stack `aux`: afterwards `dst`
holds the content of `src`, and no other stack has changed. -/
lemma copy_spec [Inhabited Γ] (w : Word) (bound : ℕ) (src dst aux : K) (h₁ : src ≠ dst)
    (h₂ : src ≠ aux) (h₃ : dst ≠ aux) (d : Data K Γ (Control Γ σ)) (hd : Good w bound d)
    (ha : d.store aux = []) :
    ∃ e, Exec w bound (StackRoutines.copy src dst aux) d e ∧
      e.state = {d.state with value := none} ∧ e.inputHead = d.inputHead ∧
      e.store dst = d.store src ∧ ∀ k, k ≠ dst → e.store k = d.store k :=
  ⟨_, StackRoutines.copy_exec w bound src dst aux h₁ h₂ h₃ d hd ha, rfl, rfl, by simp,
    fun k hk => by simp [Function.update_of_ne hk]⟩

/-- Putting a copy of the stack `src` on top of the stack `dst`, with the empty stack `aux`:
afterwards `dst` holds the content of `src` followed by its old content, and no other stack
has changed. -/
lemma copyAppend_spec [Inhabited Γ] (w : Word) (bound : ℕ) (src dst aux : K) (h₁ : src ≠ dst)
    (h₂ : src ≠ aux) (h₃ : dst ≠ aux) (d : Data K Γ (Control Γ σ)) (hd : Good w bound d)
    (ha : d.store aux = []) (hb : (d.store src).length + (d.store dst).length < bound) :
    ∃ e, Exec w bound (StackRoutines.copyAppend src dst aux) d e ∧
      e.state = {d.state with value := none} ∧ e.inputHead = d.inputHead ∧
      e.store dst = d.store src ++ d.store dst ∧ ∀ k, k ≠ dst → e.store k = d.store k :=
  ⟨_, StackRoutines.copyAppend_exec w bound src dst aux h₁ h₂ h₃ d hd ha hb, rfl, rfl,
    by simp [StackRoutines.copiedAppend],
    fun k hk => by simp [StackRoutines.copiedAppend, Function.update_of_ne hk]⟩

/-- Clearing the stack `src`: afterwards `src` is empty, and no other stack has changed. -/
lemma clear_spec (w : Word) (bound : ℕ) (src : K) (d : Data K Γ (Control Γ σ))
    (hd : Good w bound d) :
    ∃ e, Exec w bound (StackRoutines.clear src) d e ∧
      e.state = {d.state with value := none} ∧ e.inputHead = d.inputHead ∧
      e.store src = [] ∧ ∀ k, k ≠ src → e.store k = d.store k :=
  ⟨_, StackRoutines.clear_exec w bound src d hd, rfl, rfl, by simp [StackRoutines.cleared],
    fun k hk => by simp [StackRoutines.cleared, Function.update_of_ne hk]⟩

/-- One tick of the binary counter on the stack `src`, with the empty stack `aux`: the
counter is incremented, the flag of the state tells whether it overflowed, and no other stack
has changed. -/
lemma counter_spec [Inhabited Γ] (w : Word) (bound : ℕ) (src aux : K) (hne : src ≠ aux)
    (bit : Bool → Γ) (readBit : Γ → Bool) (hbit : ∀ b, readBit (bit b) = b) (xs : List Bool)
    (d : Data K Γ (Control Γ σ)) (hd : Good w bound d) (hsrc : d.store src = xs.map bit)
    (haux : d.store aux = []) :
    ∃ e, Exec w bound (BinaryCounter.counter src aux bit readBit) d e ∧
      e.state = {d.state with value := none, flag := BinaryCounter.carry xs} ∧
      e.inputHead = d.inputHead ∧
      e.store src = (BinaryCounter.increment xs).map bit ∧
      ∀ k, k ≠ src → e.store k = d.store k :=
  ⟨_, BinaryCounter.counter_exec w bound src aux hne bit readBit hbit xs d hd hsrc haux,
    rfl, rfl, by simp, fun k hk => by simp [Function.update_of_ne hk]⟩

/-- Pushing a symbol on the stack `dst`, if there is room: afterwards `dst` holds the symbol
on top of its old content, and nothing else has changed. -/
lemma push_spec (w : Word) (bound : ℕ) (dst : K) (a : Γ) (d : Data K Γ σ)
    (hd : Good w bound d) (hb : (d.store dst).length + 1 < bound) :
    ∃ e, Exec w bound (.push (fun _ => dst) (fun _ => a)) d e ∧
      e.state = d.state ∧ e.inputHead = d.inputHead ∧
      e.store dst = a :: d.store dst ∧ ∀ k, k ≠ dst → e.store k = d.store k := by
  have hg : Good w bound (pushed d dst a) := TimeBridge.good_pushed hd dst a hb
  exact ⟨_, .push d _ _ hd hg, rfl, rfl, by simp [pushed],
    fun k hk => by simp [pushed, Function.update_of_ne hk]⟩

/-- Popping the stack `src` with the update `u` of the state: afterwards the state is the
update at the old top symbol, `src` has lost its top symbol, and no other stack has changed. -/
lemma pop_spec (w : Word) (bound : ℕ) (src : K) (u : σ → Option Γ → σ) (d : Data K Γ σ)
    (hd : Good w bound d) :
    ∃ e, Exec w bound (.pop (fun _ => src) u) d e ∧
      e.state = u d.state (d.store src).head? ∧ e.inputHead = d.inputHead ∧
      e.store src = (d.store src).tail ∧ ∀ k, k ≠ src → e.store k = d.store k :=
  ⟨_, .pop d _ _ hd, rfl, rfl, by simp [popped],
    fun k hk => by simp [popped, Function.update_of_ne hk]⟩

/-- Assigning a state: nothing but the state changes. -/
lemma assign_spec (w : Word) (bound : ℕ) (u : σ → σ) (d : Data K Γ σ) (hd : Good w bound d) :
    ∃ e, Exec w bound (.assign u : Command K Γ σ) d e ∧
      e.state = u d.state ∧ e.inputHead = d.inputHead ∧ e.store = d.store :=
  ⟨_, .assign d u hd, rfl, rfl, rfl⟩

/-- A counter that can be incremented without reaching the largest value does not
overflow. -/
lemma carry_eq_false {v : List Bool} (h : BinaryCounter.value v + 1 < 2 ^ v.length) :
    BinaryCounter.carry v = false := by
  cases hc : BinaryCounter.carry v with
  | false => rfl
  | true =>
    have := BinaryCounter.increment_value v
    simp only [hc, if_true] at this
    omega

/-- The value of a counter that does not overflow grows by one. -/
lemma value_increment {v : List Bool} (hc : BinaryCounter.carry v = false) :
    BinaryCounter.value (BinaryCounter.increment v) = BinaryCounter.value v + 1 := by
  have := BinaryCounter.increment_value v
  simpa [hc] using this

/-- The counter of zeros has the value zero. -/
lemma value_replicate_false (n : ℕ) :
    BinaryCounter.value (List.replicate n false) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, BinaryCounter.value, ih]

/-- A loop whose test fails does nothing. -/
lemma loop_stop {w : Word} {bound : ℕ} {test : σ → Bool}
    {body : ChoiceLanguage.Command K Γ σ} {d e : Data K Γ σ}
    (h : ChoiceLanguage.Exec w bound (.loop test body) d e) (ht : test d.state = false) :
    e = d := by
  cases h with
  | loop_false => rfl
  | loop_true ht' _ _ => simp [ht] at ht'

end

end Lax238815Proofs.SpaceBridge.Routines
