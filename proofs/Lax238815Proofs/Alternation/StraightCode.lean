import Lax434930Proofs.SavitchProofs.StackLanguage

/-!
# Loop-free stack programs and loops over them

The stack programs of lax-434930 (`StackLanguage.Command`) have a big-step semantics `Exec`
that is a relation. Every atomic command (and a loop whose test fails) requires its start to
be good: the input head is in range, at most `|w| + 1`, and all stacks are shorter than a
bound; a push requires this also of its result. For a loop-free command the result is a
function of the start: `eff` computes it.
If a loop-free command contains at most `pushes c` pushes on every branch and all stacks of
the start are shorter than the bound by more than `pushes c`, then the command executes and
its result is `eff` of the start (`exec_eff`).

A loop whose body is loop-free is then run by iterating `eff` of the body. `Reach step I d e`
says that `e` is reached from `d` by iterating `step`, where every state from which a step is
taken satisfies `I`; if `I` implies the loop test and the bound, the loop from `d` does
whatever the loop from `e` does (`loop_of_reach`).
-/

namespace Lax238815Proofs.Alternation.TimeInSpace

open Lax434930.PolynomialTime Lax434930.SpaceMachines
open Lax434930Proofs.SavitchProofs.StackLanguage

variable {K Γ σ : Type}

/-- The result of a loop-free command, as a function of the start; a loop is treated as
doing nothing. -/
noncomputable def eff (w : Word) : Command K Γ σ → Data K Γ σ → Data K Γ σ
  | .skip, d => d
  | .assign f, d => assigned d (f d.state)
  | .input f, d => assigned d (f d.state (readInput w d.inputHead))
  | .move f, d => moved w d (f d.state)
  | .push k g, d => pushed d (k d.state) (g d.state)
  | .pop k f, d => popped d (k d.state) f
  | .seq a b, d => eff w b (eff w a d)
  | .branch t a b, d => if t d.state = true then eff w a d else eff w b d
  | .loop _ _, d => d

/-- The largest number of pushes on a branch of a loop-free command. -/
def pushes : Command K Γ σ → ℕ
  | .push _ _ => 1
  | .seq a b => pushes a + pushes b
  | .branch _ a b => max (pushes a) (pushes b)
  | _ => 0

/-- The command contains no loop. -/
def Straight : Command K Γ σ → Prop
  | .seq a b => Straight a ∧ Straight b
  | .branch _ a b => Straight a ∧ Straight b
  | .loop _ _ => False
  | _ => True

open scoped Classical in
/-- A push lengthens one stack by one and leaves the others. -/
lemma length_pushed_le (d : Data K Γ σ) (k : K) (g : Γ) (j : K) :
    ((pushed d k g).store j).length ≤ (d.store j).length + 1 := by
  by_cases hj : j = k
  · subst hj
    simp [pushed]
  · simp [pushed, Function.update_of_ne hj]

open scoped Classical in
/-- A pop lengthens no stack. -/
lemma length_popped_le (d : Data K Γ σ) (k : K) (f : σ → Option Γ → σ) (j : K) :
    ((popped d k f).store j).length ≤ (d.store j).length := by
  by_cases hj : j = k
  · subst hj
    simp [popped]
  · simp [popped, Function.update_of_ne hj]

/-- A loop-free command with at most `pushes c` pushes on every branch, started with the
input head in range and with all stacks shorter than the bound by more than `pushes c`,
executes; its result is `eff w c d`, and every stack has grown by at most `pushes c`. -/
theorem exec_eff (w : Word) (bound : ℕ) (c : Command K Γ σ) (hc : Straight c)
    (d : Data K Γ σ) (hi : d.inputHead ≤ w.length + 1)
    (hl : ∀ k, (d.store k).length + pushes c < bound) :
    Exec w bound c d (eff w c d) ∧
      ∀ k, ((eff w c d).store k).length ≤ (d.store k).length + pushes c := by
  have hd : Good w bound d := ⟨hi, fun k => by have := hl k; omega⟩
  induction c generalizing d with
  | skip => exact ⟨.skip d hd, fun k => by simp [eff]⟩
  | assign f => exact ⟨.assign d f hd, fun k => by simp [eff, assigned]⟩
  | input f => exact ⟨.input d f hd, fun k => by simp [eff, assigned]⟩
  | move f => exact ⟨.move d f hd, fun k => by simp [eff, moved]⟩
  | push k g =>
    refine ⟨.push d k g hd ⟨hi, fun j => ?_⟩, fun j => ?_⟩
    · have h₁ := length_pushed_le d (k d.state) (g d.state) j
      have h₂ := hl j
      simp only [pushes] at h₂
      omega
    · simpa [eff, pushes] using length_pushed_le d (k d.state) (g d.state) j
  | pop k f =>
    exact ⟨.pop d k f hd, fun j => by
      simpa [eff, pushes] using length_popped_le d (k d.state) f j⟩
  | seq a b iha ihb =>
    simp only [pushes] at hl
    obtain ⟨ha, hla⟩ := iha hc.1 d hi (fun k => by have := hl k; omega)
      ⟨hi, fun k => by have := hl k; omega⟩
    have hga := ha.good.2
    obtain ⟨hb, hlb⟩ := ihb hc.2 (eff w a d) hga.1
      (fun k => by have := hl k; have := hla k; omega) hga
    refine ⟨.seq ha hb, fun k => ?_⟩
    have h₁ := hla k
    have h₂ := hlb k
    simp only [eff, pushes]
    omega
  | branch t a b iha ihb =>
    simp only [pushes] at hl
    by_cases ht : t d.state = true
    · obtain ⟨ha, hla⟩ := iha hc.1 d hi
        (fun k => by have := hl k; have := le_max_left (pushes a) (pushes b); omega) hd
      refine ⟨by simpa [eff, ht] using Exec.branch_true ht ha, fun k => ?_⟩
      have h₁ := hla k
      have := le_max_left (pushes a) (pushes b)
      simp only [eff, ht, if_true, pushes]
      omega
    · obtain ⟨hb, hlb⟩ := ihb hc.2 d hi
        (fun k => by have := hl k; have := le_max_right (pushes a) (pushes b); omega) hd
      have hf : t d.state = false := by simpa using ht
      refine ⟨by simpa [eff, hf] using Exec.branch_false hf hb, fun k => ?_⟩
      have h₁ := hlb k
      have := le_max_right (pushes a) (pushes b)
      simp only [eff, hf, pushes]
      simp only [Bool.false_eq_true, if_false]
      omega
  | loop t b _ => exact hc.elim

/-- `Reach step I d e`: the state `e` is reached from `d` by iterating `step`, and every state
from which a step is taken satisfies `I`. -/
inductive Reach {S : Type} (step : S → S) (I : S → Prop) : S → S → Prop
  /-- Every state is reached from itself. -/
  | refl (d : S) : Reach step I d d
  /-- A step from a state that satisfies `I`, followed by a run. -/
  | head {d e : S} : I d → Reach step I (step d) e → Reach step I d e

namespace Reach

variable {S : Type} {step : S → S} {I J : S → Prop} {d e f : S}

/-- One step from a state that satisfies the invariant. -/
lemma single (h : I d) : Reach step I d (step d) := .head h (.refl _)

/-- Two runs, one after the other. -/
lemma trans (h₁ : Reach step I d e) (h₂ : Reach step I e f) : Reach step I d f := by
  induction h₁ with
  | refl => exact h₂
  | head hI _ ih => exact .head hI (ih h₂)

/-- A run under an invariant is a run under every weaker invariant. -/
lemma mono (h : Reach step I d e) (hIJ : ∀ s, I s → J s) : Reach step J d e := by
  induction h with
  | refl => exact .refl _
  | head hI _ ih => exact .head (hIJ _ hI) ih

end Reach

/-- A loop with a loop-free body: if `e` is reached from `d` by iterating the body, through
states that pass the loop test, have the input head in range and have all stacks shorter than
the bound by more than the number of pushes of the body, then the loop from `d` ends where
the loop from `e` ends. -/
theorem loop_of_reach (w : Word) (bound : ℕ) (test : σ → Bool) (body : Command K Γ σ)
    (hbody : Straight body) (I : Data K Γ σ → Prop)
    (hI : ∀ d, I d → test d.state = true ∧ d.inputHead ≤ w.length + 1 ∧
      ∀ k, (d.store k).length + pushes body < bound)
    {d e f : Data K Γ σ} (hr : Reach (eff w body) I d e)
    (he : Exec w bound (.loop test body) e f) : Exec w bound (.loop test body) d f := by
  induction hr with
  | refl => exact he
  | head hd _ ih =>
    obtain ⟨ht, hi, hl⟩ := hI _ hd
    exact .loop_true ht (exec_eff w bound body hbody _ hi hl).1 (ih he)

end Lax238815Proofs.Alternation.TimeInSpace
