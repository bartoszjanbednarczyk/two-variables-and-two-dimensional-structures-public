import Lax238815Proofs.TimeBridge.Pairing
import Lax434930Proofs.InclusionAux.VerifierRoutine

/-!
# The embedded verifier with an instruction count

The library lax-434930 runs a machine with stacks (a `TM2` of mathlib) inside a stack program
of its space language: one round of a loop selects the instruction block of the current label
and executes it. The body of the loop has no loops, so a round executes a constant number of
instructions, and the whole run executes at most that constant times the number of steps of
the machine. The two lemmas are `StackSpaceInterpreter.run_execution` and
`VerifierRoutine.execution` of lax-434930 (Apache-2.0), adapted to carry the count.
-/

namespace Lax238815Proofs.TimeBridge

open Turing Lax434930.PolynomialTime Lax434930.SpaceMachines
open Lax434930Proofs Lax434930Proofs.SavitchProofs
open Lax434930Proofs.SavitchProofs.StackLanguage
open Lax434930Proofs.InclusionAux
open scoped Classical

noncomputable section

section Interpreter

variable {K Γ Λ σ : Type} [Inhabited Γ]

/-- The program of an instruction block of the machine has no loops. -/
lemma loopFree_statement (q : TM2.Stmt (fun _ : K => Γ) Λ σ) :
    LoopFree (StackSpaceInterpreter.statement q) := by
  induction q with
  | push k f q ih => exact ⟨trivial, ih⟩
  | pop k f q ih => exact ⟨trivial, ih⟩
  | peek k f q ih => exact ⟨⟨trivial, ⟨trivial, trivial⟩, trivial⟩, ih⟩
  | load f q ih => exact ⟨trivial, ih⟩
  | branch f q r ihq ihr => exact ⟨ihq, ihr⟩
  | goto f => exact trivial
  | halt => exact trivial

/-- The selection of the instruction block of the current label has no loops. -/
lemma loopFree_select (M : Λ → TM2.Stmt (fun _ : K => Γ) Λ σ) (labels : List Λ) :
    LoopFree (StackSpaceInterpreter.select M labels) := by
  induction labels with
  | nil => exact trivial
  | cons l labels ih => exact ⟨loopFree_statement (M l), ih⟩

-- adapted from lax-434930 (Apache-2.0)
/-- A run of `n` steps of the machine to a halted configuration is an execution of the
interpreter with at most `n * (s + 2)` instructions, where `s` is the size of the body of
its loop. -/
lemma run_execT (M : Λ → TM2.Stmt (fun _ : K => Γ) Λ σ)
    (labels : List Λ) (hlabels : ∀ l, l ∈ labels) (C : ℕ)
    (hC : ∀ l, TM2Bounds.pushes (M l) ≤ C) (w : Word) (bound i : ℕ)
    (hi : i ≤ w.length + 1) {n : ℕ} {c d : TM2.Cfg (fun _ : K => Γ) Λ σ}
    (h : Time.Run (TM2.step M) n c d) (ht : d.l = none)
    (hb : ∀ k, (c.stk k).length + C * n < bound) :
    ExecT w bound (StackSpaceInterpreter.program M labels)
      (StackSpaceInterpreter.encode c i) (StackSpaceInterpreter.encode d i)
      (n * (straight (StackSpaceInterpreter.select M labels) + 2)) := by
  induction h with
  | zero c =>
    have hg : Good w bound (StackSpaceInterpreter.encode c i) := by
      refine ⟨hi, fun k => ?_⟩
      simpa [StackSpaceInterpreter.encode, StackSpaceInterpreter.view] using hb k
    exact (ExecT.loop_false _ _ _ hg
      (by simp [StackSpaceInterpreter.encode, StackSpaceInterpreter.view, ht])).weaken
      (Nat.zero_le _)
  | @cons n c e d hs hr ih =>
    cases c with
    | mk label v S =>
      cases label with
      | none => simp [TM2.step] at hs
      | some l =>
        have he : TM2.stepAux (M l) v S = e := Option.some.inj hs
        have hsize : ∀ k, (S k).length + TM2Bounds.pushes (M l) < bound := by
          intro k
          have hh := hb k
          have hc := hC l
          simp only [Nat.mul_succ] at hh
          change (S k).length + (C * n + C) < bound at hh
          omega
        have hbody := StackSpaceInterpreter.select_execution M labels l (hlabels l) w bound
          v S i hi hsize
        have hb' : ∀ k, (e.stk k).length + C * n < bound := by
          intro k
          have hh := hb k
          have hs := TM2Bounds.stepAux_length (M l) v S k
          rw [he] at hs
          have hc := hC l
          simp only [Nat.mul_succ] at hh
          change (S k).length + (C * n + C) < bound at hh
          omega
        rw [he] at hbody
        refine (ExecT.loop_true rfl (ExecT.of_loopFree hbody (loopFree_select M labels))
          (ih ht hb')).weaken ?_
        rw [Nat.succ_mul]
        omega

end Interpreter

section Verifier

-- The proof adapted from the library relies on the library's unification setting.
set_option backward.isDefEq.respectTransparency false

attribute [local instance] FinTM2.ΛFin

variable {f : Word → Bool} (M : TM2ComputableInPolyTime id Computability.encodeBool f)
variable {J τ : Type}

/-- The number of instructions of one round of the interpreter of the verifier. -/
def roundCost : ℕ :=
  straight (StackSpaceInterpreter.select (VerifierRoutine.instructions M)
    (Finset.univ : Finset M.tm.Λ).toList) + 2

-- adapted from lax-434930 (Apache-2.0)
/-- The embedded verifier, run on the word `xs`, executes at most `time(|xs|)` rounds of
`roundCost M` instructions each, and ends with the answer `f xs` on its output stack. -/
lemma verifier_execT (keys : CommandEmbedding.KeyMap M.tm.K J)
    (state : VerifierRoutine.Control M → τ) (readState : τ → VerifierRoutine.Control M)
    (hstate : ∀ s, readState (state s) = s)
    (frame : J → List (VerifierRoutine.Alphabet M)) (w xs : Word) (bound i : ℕ)
    (hi : i ≤ w.length + 1)
    (hf : ∀ j, keys.read j = none → (frame j).length < bound)
    (hb : xs.length + TM2Bounds.factor M.tm * M.time.eval xs.length < bound) :
    ExecT w bound (VerifierRoutine.code M keys state readState)
      (VerifierRoutine.point M keys state frame (VerifierRoutine.initial M xs) i)
      (VerifierRoutine.point M keys state frame (VerifierRoutine.finalCfg M (f xs)) i)
      (M.time.eval xs.length * roundCost M) := by
  let h := M.outputsFun xs
  have hr : Time.Run (TM2.step M.tm.m) h.steps
      (initList M.tm (xs.map M.inputAlphabet.symm))
      (haltList M.tm [M.outputAlphabet.symm (f xs)]) := by
    exact Time.Run.of_iterate h.evals_in_steps
  have hmap := HomogeneousStacks.run_correct M.tm.m hr
  have hdec : M.tm.decidableEqK = (fun a b => Classical.propDecidable (a = b)) :=
    Subsingleton.elim _ _
  rw [hdec] at hmap
  have ht : h.steps ≤ M.time.eval xs.length := h.steps_le_m
  have hbound : ∀ k, ((VerifierRoutine.initial M xs).stk k).length +
      TM2Bounds.factor M.tm * h.steps < bound := by
    intro k
    have hlen : ((VerifierRoutine.initial M xs).stk k).length ≤ xs.length := by
      rw [VerifierRoutine.initial_stack]
      split <;> simp
    exact (Nat.add_le_add hlen (Nat.mul_le_mul_left _ ht)).trans_lt hb
  have he := run_execT
    (VerifierRoutine.instructions M) Finset.univ.toList
    (by intro l; simp) (TM2Bounds.factor M.tm)
    (fun l => by
      simp only [VerifierRoutine.instructions, HomogeneousStacks.pushes_statement]
      exact TM2Bounds.pushes_le_factor M.tm l)
    w bound i hi (n := h.steps) (c := VerifierRoutine.initial M xs)
    (d := VerifierRoutine.finalCfg M (f xs)) hmap rfl hbound
  exact (embed_execT keys id id state readState (fun _ => rfl) hstate frame w bound hf
    he).weaken (Nat.mul_le_mul_right _ ht)

end Verifier

end

end Lax238815Proofs.TimeBridge
