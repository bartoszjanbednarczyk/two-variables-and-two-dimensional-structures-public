import Lax238815Proofs.TimeBridge.MachineTree

/-!
# Instruction counts for stack programs with choices

A stack program with Boolean choices runs as a tree: a configuration has one successor for
each value of the choice bit. `TreeH` is the library's tree of such a run with a bound on its
height, that is, on the number of instructions executed on a branch. The tree and its lemmas
are adapted from `InclusionAux/ChoiceProofs/StackCompilation.lean` of lax-434930 (Apache-2.0).
The main result is that every computation of the compiled machine has at most
`h * (2 * bound + 3) + 1` steps if the tree has height at most `h` and all stacks stay below
`bound`.
-/

namespace Lax238815Proofs.TimeBridge

open Lax434930.PolynomialTime Lax434930.SpaceMachines
open Lax434930Proofs.SavitchProofs Lax434930Proofs.SavitchProofs.MachinePaths
open Lax434930Proofs.InclusionAux.ChoiceProofs
open Lax434930Proofs.InclusionAux.ChoiceProofs.NondeterministicStack
open scoped Classical

noncomputable section

variable {K Γ Q : Type}

-- adapted from lax-434930 (Apache-2.0)
/-- On the input `w`, every branch of the program `P` from the configuration `c` reaches a
configuration satisfying `post` after at most `h` instructions, and all configurations on
the way have their input head on the input and their stacks below `bound`. -/
inductive TreeH (P : Program K Γ Q) (w : Word) (bound : ℕ)
    (post : StackMachine.Config K Γ Q → Prop) : ℕ → StackMachine.Config K Γ Q → Prop
  | leaf {h : ℕ} {c : StackMachine.Config K Γ Q} :
      StackMachine.Good w bound c → post c → TreeH P w bound post h c
  | branch {h : ℕ} {c : StackMachine.Config K Γ Q} (next : Bool → StackMachine.Config K Γ Q) :
      StackMachine.Good w bound c →
      (∀ b, (P.resolve b).step w c = some (next b)) →
      (∀ b, TreeH P w bound post h (next b)) →
      TreeH P w bound post (h + 1) c

namespace TreeH

variable {P : Program K Γ Q} {w : Word} {bound : ℕ}
  {post next : StackMachine.Config K Γ Q → Prop} {c : StackMachine.Config K Γ Q} {h h' : ℕ}

/-- The bound on the height of a tree may be increased. -/
lemma mono (ht : TreeH P w bound post h c) (hh : h ≤ h') : TreeH P w bound post h' c := by
  induction ht generalizing h' with
  | leaf hg hp => exact .leaf hg hp
  | branch succ hg hs _ ih =>
    obtain ⟨k, rfl⟩ : ∃ k, h' = k + 1 := ⟨h' - 1, by omega⟩
    exact .branch succ hg hs (fun b => ih b (by omega))

-- adapted from lax-434930 (Apache-2.0)
/-- The target set of a tree may be enlarged. -/
lemma weaken (ht : TreeH P w bound post h c) (hn : ∀ d, post d → next d) :
    TreeH P w bound next h c := by
  induction ht with
  | leaf hg hp => exact .leaf hg (hn _ hp)
  | branch succ hg hs _ ih => exact .branch succ hg hs ih

-- adapted from lax-434930 (Apache-2.0)
/-- A tree depends only on the instructions of the program. -/
lemma change_program {A B : Program K Γ Q} (hc : A.code = B.code)
    (ht : TreeH A w bound post h c) : TreeH B w bound post h c := by
  induction ht with
  | leaf hg hp => exact .leaf hg hp
  | branch succ hg hs _ ih =>
    apply TreeH.branch succ hg ?_ ih
    intro b
    simpa only [StackMachine.Program.step, Program.resolve, ← hc] using hs b

end TreeH

variable [Fintype K] [Fintype Γ] [Fintype Q]
variable (P : Program K Γ Q) (w : Word) (bound : ℕ)

-- adapted from lax-434930 (Apache-2.0)
/-- For a program tree of height at most `h` under the bound `bound`, every branch of the
compiled machine from `encode P c` reaches the encoding of a `post` configuration within
`h * (2 * bound + 3)` steps, or stops before. -/
lemma compile_treeH {post : StackMachine.Config K Γ Q → Prop}
    {c : StackMachine.Config K Γ Q} {h : ℕ} (ht : TreeH P w bound post h c) :
    Within (compile P) w (fun d => ∃ e, post e ∧ encode P e = d) (h * (2 * bound + 3))
      (encode P c) := by
  induction ht with
  | leaf hg hp => exact .leaf ⟨_, hp, rfl⟩
  | @branch h c succ hg hs _ ih =>
    rw [Nat.succ_mul]
    apply instruction_within P w _ bound c hg
    intro b
    exact ⟨succ b, hs b, ih b⟩

-- adapted from lax-434930 (Apache-2.0)
/-- If the run of the program from its initial configuration is a tree of height at most `h`
under the bound `bound`, whose leaves are halted, then every computation of the compiled
machine on `w` has at most `h * (2 * bound + 3) + 1` steps. -/
theorem compiled_run_le {post : StackMachine.Config K Γ Q → Prop} {h : ℕ}
    (ht : TreeH P w bound post h P.initial)
    (hhalt : ∀ c, post c → P.code c.state (readInput w c.inputHead) = .halt)
    (n : ℕ) (d : (compile P).Config) (hr : (compile P).Run w n d) :
    n ≤ h * (2 * bound + 3) + 1 := by
  have hw := init_within P w _ (compile_treeH P w bound ht)
  refine hw.path_le ?_ n d (run_path hr)
  rintro d ⟨c, hc, rfl⟩
  exact terminal P w c (hhalt c hc)

end

end Lax238815Proofs.TimeBridge
