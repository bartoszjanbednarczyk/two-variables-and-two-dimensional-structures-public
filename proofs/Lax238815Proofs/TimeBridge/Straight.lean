import Lax238815Proofs.TimeBridge.ChoiceCost
import Lax434930Proofs.InclusionAux.CommandEmbedding
import Lax434930Proofs.InclusionAux.ChoiceProofs.ChoiceRoutines

/-!
# Tools for instruction counts

Three tools for proving instruction counts of concrete programs. A command without loops
executes at most as many instructions as its size, so a count for it comes for free from an
execution of the library. Renaming the stacks and enlarging the alphabet and the state of a
command (the library's `CommandEmbedding`, lax-434930, Apache-2.0, whose proof is adapted
here) keeps the count. A deterministic command followed by a command with choices adds the
counts (adapted from `total_det_seq` in `InclusionAux/ChoiceProofs/ChoiceRoutines.lean` of the
same library).
-/

namespace Lax238815Proofs.TimeBridge

open Lax434930.PolynomialTime Lax434930.SpaceMachines
open Lax434930Proofs Lax434930Proofs.SavitchProofs
open Lax434930Proofs.SavitchProofs.StackLanguage
open Lax434930Proofs.InclusionAux.ChoiceProofs
open scoped Classical

noncomputable section

variable {K J Γ Δ σ τ : Type}

/-- The size of a command. For a command without loops (`LoopFree`), it is an upper bound on
the number of instructions that its compiled block executes; the value on loops is
irrelevant. -/
def straight : Command K Γ σ → ℕ
  | .seq a b => straight a + straight b + 1
  | .branch _ a b => max (straight a) (straight b) + 1
  | .loop _ _ => 0
  | _ => 1

/-- The command contains no loop. -/
def LoopFree : Command K Γ σ → Prop
  | .seq a b => LoopFree a ∧ LoopFree b
  | .branch _ a b => LoopFree a ∧ LoopFree b
  | .loop _ _ => False
  | _ => True

/-- An execution of a command without loops executes at most as many instructions as the
size of the command. -/
lemma ExecT.of_loopFree {w : Word} {bound : ℕ} {c : Command K Γ σ} {d e : Data K Γ σ}
    (h : Exec w bound c d e) (hc : LoopFree c) : ExecT w bound c d e (straight c) := by
  induction h with
  | skip d hd => exact .skip d hd
  | assign d f hd => exact .assign d f hd
  | input d f hd => exact .input d f hd
  | move d f hd => exact .move d f hd
  | push d k g hd he => exact .push d k g hd he
  | pop d k f hd => exact .pop d k f hd
  | seq _ _ ih₁ ih₂ => exact .seq (ih₁ hc.1) (ih₂ hc.2)
  | branch_true ht _ ih =>
    exact (ExecT.branch_true ht (ih hc.1)).weaken
      (Nat.succ_le_succ (le_max_left _ _))
  | branch_false ht _ ih =>
    exact (ExecT.branch_false ht (ih hc.2)).weaken
      (Nat.succ_le_succ (le_max_right _ _))
  | loop_false test body d hd ht => exact hc.elim
  | loop_true ht _ _ ih₁ ih₂ => exact hc.elim

section Embedding

-- The proof adapted from the library relies on the library's unification setting.
set_option backward.isDefEq.respectTransparency false

-- adapted from lax-434930 (Apache-2.0)
/-- Renaming the stacks and enlarging the alphabet and the state of a command keeps its
executions and their instruction counts. -/
lemma embed_execT (e : CommandEmbedding.KeyMap K J) (symbol : Γ → Δ) (readSymbol : Δ → Γ)
    (state : σ → τ) (readState : τ → σ)
    (hSymbol : ∀ g, readSymbol (symbol g) = g) (hState : ∀ s, readState (state s) = s)
    (frame : J → List Δ) (w : Word) (bound : ℕ)
    (hf : ∀ j, e.read j = none → (frame j).length < bound)
    {c : Command K Γ σ} {d f : Data K Γ σ} {n : ℕ} (h : ExecT w bound c d f n) :
    ExecT w bound (CommandEmbedding.command e symbol readSymbol state readState c)
      (CommandEmbedding.data e symbol state frame d)
      (CommandEmbedding.data e symbol state frame f) n := by
  induction h with
  | skip d hd => exact .skip _ (CommandEmbedding.good e symbol state frame w bound d hd hf)
  | assign d f hd =>
    simpa only [CommandEmbedding.command, CommandEmbedding.data_assigned,
      CommandEmbedding.data, assigned, hState] using
      ExecT.assign (CommandEmbedding.data e symbol state frame d)
        (fun s => state (f (readState s)))
        (CommandEmbedding.good e symbol state frame w bound d hd hf)
  | input d f hd =>
    simpa only [CommandEmbedding.command, CommandEmbedding.data_assigned,
      CommandEmbedding.data, assigned, hState] using
      ExecT.input (CommandEmbedding.data e symbol state frame d)
        (fun s i => state (f (readState s) i))
        (CommandEmbedding.good e symbol state frame w bound d hd hf)
  | move d f hd =>
    simpa only [CommandEmbedding.command, CommandEmbedding.data_moved,
      CommandEmbedding.data, moved, hState] using
      ExecT.move (CommandEmbedding.data e symbol state frame d) (fun s => f (readState s))
        (CommandEmbedding.good e symbol state frame w bound d hd hf)
  | push d k g hd he =>
    have hp := CommandEmbedding.good e symbol state frame w bound
      (pushed d (k d.state) (g d.state)) he hf
    rw [CommandEmbedding.data_pushed] at hp
    simpa only [CommandEmbedding.command, CommandEmbedding.data_pushed,
      CommandEmbedding.data, pushed, CommandEmbedding.store_update, List.map_cons,
      CommandEmbedding.store_key, hState] using
      ExecT.push (CommandEmbedding.data e symbol state frame d)
        (fun s => e.key (k (readState s)))
        (fun s => symbol (g (readState s)))
        (CommandEmbedding.good e symbol state frame w bound d hd hf)
        (by simpa only [CommandEmbedding.data, hState] using hp)
  | pop d k f hd =>
    rw [CommandEmbedding.data_popped e symbol readSymbol state readState hSymbol hState]
    simpa only [CommandEmbedding.command, CommandEmbedding.data, hState] using
      ExecT.pop (CommandEmbedding.data e symbol state frame d)
        (fun s => e.key (k (readState s)))
        (fun s g => state (f (readState s) (g.map readSymbol)))
        (CommandEmbedding.good e symbol state frame w bound d hd hf)
  | seq _ _ ih₁ ih₂ => exact .seq ih₁ ih₂
  | branch_true ht _ ih =>
    exact .branch_true (by simpa [CommandEmbedding.data, hState] using ht) ih
  | branch_false ht _ ih =>
    exact .branch_false (by simpa [CommandEmbedding.data, hState] using ht) ih
  | loop_false test body d hd ht =>
    exact .loop_false _ _ _ (CommandEmbedding.good e symbol state frame w bound d hd hf)
      (by simpa [CommandEmbedding.data, hState] using ht)
  | loop_true ht _ _ ih₁ ih₂ =>
    exact .loop_true (by simpa [CommandEmbedding.data, hState] using ht) ih₁ ih₂
  | weaken _ hle ih => exact .weaken ih hle

end Embedding

-- adapted from lax-434930 (Apache-2.0)
/-- A deterministic command with `n` instructions followed by a command with choices that
terminates within `m` instructions terminates within `n + m + 1` instructions. -/
lemma TotalT.det_seq {w : Word} {bound : ℕ} {a : Command K Γ σ}
    {b : ChoiceLanguage.Command K Γ σ} {d e : Data K Γ σ} {n m : ℕ}
    (ha : ExecT w bound a d e n) (hb : TotalT w bound b e m) :
    TotalT w bound (.seq (.det a) b) d (n + m + 1) :=
  .seq (.det ha) (fun _ hf => (ChoiceLanguage.det_exec_iff ha.exec).mp hf ▸ hb)

end

end Lax238815Proofs.TimeBridge
