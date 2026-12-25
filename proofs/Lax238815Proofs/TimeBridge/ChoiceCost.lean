import Lax238815.DecisionProblems
import Lax238815Proofs.TimeBridge.ProgramTree
import Lax238815Proofs.TimeBridge.CostSemantics
import Lax434930Proofs.InclusionAux.ChoiceProofs.ChoiceMachine

/-!
# Nondeterministic stack programs with instruction counts, and their running time

`TotalT` is the library's relation `Total` (every choice terminates) of the structured
language with Boolean choices, with a bound on the number of instructions executed on a
branch, and `CompletesH` is the library's `Block.Completes` with a bound on the height of the
tree. The two relations and the compilation lemmas are adapted from `ChoiceLanguage.lean`,
`ChoiceBlocks.lean`, `ChoiceTrees.lean`, `ChoiceComposition.lean` and `ChoiceMachine.lean` in
`InclusionAux/ChoiceProofs/` of lax-434930 (Apache-2.0), to carry that bound. The main results
are `machine_time`, a bound on the length of every computation of the machine of a program,
and `ntime_of_total`, which puts the language of a program into a nondeterministic time class.
-/

namespace Lax238815Proofs.TimeBridge

open Lax434930.PolynomialTime Lax434930.SpaceMachines
open Lax434930Proofs.SavitchProofs Lax434930Proofs.SavitchProofs.MachinePaths
open Lax434930Proofs.InclusionAux.ChoiceProofs
open Lax434930Proofs.InclusionAux.ChoiceProofs.NondeterministicStack
open Lax434930Proofs.InclusionAux.ChoiceProofs.ChoiceLanguage
open Lax238815.DecisionProblems
open scoped Classical

noncomputable section

variable {K Γ σ : Type}

-- adapted from lax-434930 (Apache-2.0)
/-- From the data `d`, every branch of the command `c` on the input `w` terminates, all stacks
stay below `bound`, and the compiled block executes at most `n` instructions on every
branch. -/
inductive TotalT (w : Word) (bound : ℕ) : Command K Γ σ → Data K Γ σ → ℕ → Prop
  | det {code d e n} : ExecT w bound code d e n → TotalT w bound (.det code) d n
  | choose (d : Data K Γ σ) (f : σ → Bool → σ) : Good w bound d →
      TotalT w bound (.choose f) d 1
  | seq {a b d n m} : TotalT w bound a d n →
      (∀ e, Exec w bound a d e → TotalT w bound b e m) →
      TotalT w bound (.seq a b) d (n + m + 1)
  | branch_true {test yes no d n} : test d.state = true → TotalT w bound yes d n →
      TotalT w bound (.branch test yes no) d (n + 1)
  | branch_false {test yes no d n} : test d.state = false → TotalT w bound no d n →
      TotalT w bound (.branch test yes no) d (n + 1)
  | loop_false (test : σ → Bool) (body) (d : Data K Γ σ) : Good w bound d →
      test d.state = false → TotalT w bound (.loop test body) d 0
  | loop_true {test body d n m} : test d.state = true → TotalT w bound body d n →
      (∀ e, Exec w bound body d e → TotalT w bound (.loop test body) e m) →
      TotalT w bound (.loop test body) d (n + m + 2)
  | weaken {c d n m} : TotalT w bound c d n → n ≤ m → TotalT w bound c d m

/-- A terminating program with an instruction count is terminating in the sense of the
library. -/
lemma TotalT.total {w : Word} {bound : ℕ} {c : Command K Γ σ} {d : Data K Γ σ} {n : ℕ}
    (h : TotalT w bound c d n) : Total w bound c d := by
  induction h with
  | det he => exact .det he.exec
  | choose d f hd => exact .choose d f hd
  | seq _ _ ih₁ ih₂ => exact .seq ih₁ ih₂
  | branch_true ht _ ih => exact .branch_true ht ih
  | branch_false ht _ ih => exact .branch_false ht ih
  | loop_false test body d hd ht => exact .loop_false test body d hd ht
  | loop_true ht _ _ ih₁ ih₂ => exact .loop_true ht ih₁ ih₂
  | weaken _ _ ih => exact ih

/-- The first data of a terminating program respect the bound. -/
lemma TotalT.good {w : Word} {bound : ℕ} {c : Command K Γ σ} {d : Data K Γ σ} {n : ℕ}
    (h : TotalT w bound c d n) : Good w bound d := h.total.good

-- adapted from lax-434930 (Apache-2.0)
/-- From the data `d`, every branch of the block `B` reaches, after at most `h` instructions,
its exit with data satisfying `post`. -/
def CompletesH (B : Block K Γ σ) (w : Word) (bound : ℕ) (s : σ) (d : Data K Γ σ)
    (post : Data K Γ σ → Prop) (h : ℕ) : Prop :=
  TreeH (B.program s) w bound
    (fun c => ∃ e, B.done c.state = some e.state ∧ B.point c.state e = c ∧
      Good w bound e ∧ post e)
    h (B.point (B.entry d.state) d)

section Blocks

-- The proofs adapted from the library rely on the library's unification setting.
set_option backward.isDefEq.respectTransparency false

-- adapted from lax-434930 (Apache-2.0)
/-- A tree of a block is a tree of every block that contains it, continued at its leaves. -/
lemma lift_treeH (A B : Block K Γ σ) (f : A.State → B.State)
    (hc : ∀ q i, A.done q = none → B.code (f q) i = mapInstruction f (A.code q i))
    (w : Word) (bound : ℕ) (s t : σ)
    {post : StackMachine.Config K Γ A.State → Prop}
    {next : StackMachine.Config K Γ B.State → Prop}
    {c : StackMachine.Config K Γ A.State} {h₁ h₂ : ℕ}
    (h : TreeH (A.program s) w bound post h₁ c)
    (hl : ∀ d, post d → TreeH (B.program t) w bound next h₂ (mapConfig f d)) :
    TreeH (B.program t) w bound next (h₁ + h₂) (mapConfig f c) := by
  induction h with
  | leaf _ hp => exact (hl _ hp).mono (by omega)
  | @branch h c succ hg hs _ ih =>
    have hd : A.done c.state = none := by
      cases he : A.done c.state with
      | none => rfl
      | some v =>
        have hh := A.done_halt c.state v he (readInput w c.inputHead)
        have hf := hs false
        simp [Block.program, StackMachine.Program.step, Program.resolve, Instruction.resolve,
          hh] at hf
    have : h + 1 + h₂ = h + h₂ + 1 := by omega
    rw [this]
    exact .branch (fun b => mapConfig f (succ b)) hg
      (fun b => map_step (A.program s) (B.program t) f w c (succ b)
        (hc c.state (readInput w c.inputHead) hd) b (hs b)) ih

-- adapted from lax-434930 (Apache-2.0)
/-- A jump inside a block costs one instruction. -/
lemma jump_treeH (B : Block K Γ σ) (w : Word) (bound : ℕ) (s : σ)
    (d : Data K Γ σ) (q q' : B.State) (hd : Good w bound d)
    (hc : B.code q (readInput w d.inputHead) = .move .stay q')
    {post : StackMachine.Config K Γ B.State → Prop} {h : ℕ}
    (ht : TreeH (B.program s) w bound post h (B.point q' d)) :
    TreeH (B.program s) w bound post (h + 1) (B.point q d) := by
  apply TreeH.branch (c := B.point q d) (fun _ => B.point q' d) hd ?_ (fun _ => ht)
  intro b
  simp [Block.program, Block.point, StackMachine.Program.step, Program.resolve,
    Instruction.resolve, hc, Move.apply, Nat.min_eq_left hd.1]

-- adapted from lax-434930 (Apache-2.0)
/-- A tree of a block does not depend on the initial state of the program. -/
lemma change_startH (B : Block K Γ σ) (w : Word) (bound : ℕ) (s t : σ)
    {post : StackMachine.Config K Γ B.State → Prop} {c : StackMachine.Config K Γ B.State}
    {h : ℕ} (ht : TreeH (B.program s) w bound post h c) :
    TreeH (B.program t) w bound post h c := by
  induction ht with
  | leaf hg hp => exact .leaf hg hp
  | branch succ hg hs _ ih => exact .branch succ hg hs ih

-- adapted from lax-434930 (Apache-2.0)
/-- The condition at the exit of a block may be weakened. -/
lemma completesH_mono (B : Block K Γ σ) (w : Word) (bound : ℕ) (s : σ)
    {d : Data K Γ σ} {post next : Data K Γ σ → Prop} {h : ℕ}
    (hc : CompletesH B w bound s d post h) (hp : ∀ e, post e → next e) :
    CompletesH B w bound s d next h := by
  exact hc.weaken (by
    rintro c ⟨e, he, hpoint, hg, hpost⟩
    exact ⟨e, he, hpoint, hg, hp e hpost⟩)

/-- The bound on the number of instructions of a block may be increased. -/
lemma completesH_le (B : Block K Γ σ) (w : Word) (bound : ℕ) (s : σ)
    {d : Data K Γ σ} {post : Data K Γ σ → Prop} {h h' : ℕ}
    (hc : CompletesH B w bound s d post h) (hh : h ≤ h') :
    CompletesH B w bound s d post h' :=
  TreeH.mono hc hh

-- adapted from lax-434930 (Apache-2.0)
/-- A path of `n` instructions of a deterministic block is a tree of height `n` of the same
block seen as a block with choices. -/
lemma embed_path_treeH (B : StackLanguage.Block K Γ σ) (w : Word) (bound : ℕ) (s : σ)
    {n : ℕ} {c d : StackMachine.Config K Γ B.State}
    (hp : Path (StackMachine.SafeStep (B.program s) w bound) n c d)
    {post : StackMachine.Config K Γ B.State → Prop} {h : ℕ}
    (ht : TreeH ((embed B).program s) w bound post h d) :
    TreeH ((embed B).program s) w bound post (n + h) c := by
  induction hp with
  | nil => exact ht.mono (by omega)
  | @cons n c d e he _ ih =>
    have : n + 1 + h = n + h + 1 := by omega
    rw [this]
    apply TreeH.branch (fun _ => d) he.2.1 ?_ (fun _ => ih ht)
    intro b
    change (StackMachine.Program.mk (B.entry s)
      (fun q i => (embedInstruction (B.code q i)).resolve b)
      (fun q => (B.done q).isSome)).step w c = some d
    simpa only [resolve_embed] using! he.1

-- adapted from lax-434930 (Apache-2.0)
/-- A deterministic block that runs in `n` instructions completes within `n` instructions as
a block with choices. -/
lemma embed_completesH (B : StackLanguage.Block K Γ σ) (w : Word) (bound : ℕ) (s : σ)
    {d e : Data K Γ σ} {n : ℕ} (h : RunsN B w bound d e n) :
    CompletesH (embed B) w bound s d (fun f => f = e) n := by
  obtain ⟨hd, he, q, hq, hn⟩ := h
  apply change_startH _ w bound d.state s
  have ht := embed_path_treeH B w bound d.state hn (h := 0)
    (post := fun c => ∃ f : Data K Γ σ, (embed B).done c.state = some f.state ∧
      (embed B).point c.state f = c ∧ Good w bound f ∧ f = e)
    (.leaf he ⟨e, hq, rfl, he, rfl⟩)
  exact ht.mono (by omega)

-- adapted from lax-434930 (Apache-2.0)
/-- A choice completes within one instruction. -/
lemma choose_completesH [Fintype σ] (f : σ → Bool → σ) (w : Word) (bound : ℕ) (s : σ)
    (d : Data K Γ σ) (hd : Good w bound d) (post : Data K Γ σ → Prop)
    (hp : ∀ b, post (assigned d (f d.state b))) :
    CompletesH (atomic (fun s _ => .choose (f s))) w bound s d post 1 := by
  let B := atomic (K := K) (Γ := Γ) (fun s _ => .choose (f s))
  apply TreeH.branch (h := 0) (c := B.point (B.entry d.state) d)
    (fun b => B.point (true, f d.state b) (assigned d (f d.state b))) hd
  · intro b
    simp [B, atomic, Block.program, Block.point, StackMachine.Program.step, Program.resolve,
      Instruction.resolve, mapInstruction, Function.comp_def, assigned,
      StackLanguage.assigned, Move.apply, Nat.min_eq_left hd.1]
  · intro b
    exact .leaf hd ⟨assigned d (f d.state b), rfl, rfl, hd, hp b⟩

-- adapted from lax-434930 (Apache-2.0)
/-- A sequence completes within the instructions of its two parts and one jump. -/
lemma sequence_completesH (A B : Block K Γ σ) (w : Word) (bound : ℕ) (s : σ)
    {d : Data K Γ σ} {post next : Data K Γ σ → Prop} {h₁ h₂ : ℕ}
    (ha : CompletesH A w bound s d post h₁)
    (hb : ∀ e, post e → CompletesH B w bound s e next h₂) :
    CompletesH (sequence A B) w bound s d next (h₁ + h₂ + 1) := by
  have hmain : TreeH ((sequence A B).program s) w bound
      (fun c => ∃ f, (sequence A B).done c.state = some f.state ∧
        (sequence A B).point c.state f = c ∧ Good w bound f ∧ next f)
      (h₁ + (h₂ + 0 + 1)) (mapConfig Sum.inl (A.point (A.entry d.state) d)) := by
    apply lift_treeH A (sequence A B) Sum.inl
      (by intro q i hq; simp [ChoiceLanguage.sequence, hq]) w bound s s ha
    rintro c ⟨e, hq, hpoint, he, hp⟩
    have hr : TreeH ((sequence A B).program s) w bound
        (fun c => ∃ f, (sequence A B).done c.state = some f.state ∧
          (sequence A B).point c.state f = c ∧ Good w bound f ∧ next f)
        (h₂ + 0) ((sequence A B).point (.inr (B.entry e.state)) e) := by
      apply lift_treeH B (sequence A B) Sum.inr (by intro q i _; rfl)
        w bound s s (hb e hp)
      rintro c' ⟨f, hq', hpoint', hf, hp'⟩
      exact .leaf (by rw [← hpoint']; exact hf)
        ⟨f, hq', congrArg (mapConfig Sum.inr) hpoint', hf, hp'⟩
    have hj := jump_treeH (sequence A B) w bound s e (.inl c.state) (.inr (B.entry e.state))
      he (by simp [ChoiceLanguage.sequence, hq]) hr
    exact congrArg (mapConfig Sum.inl) hpoint ▸ hj
  exact TreeH.mono hmain (by omega)

-- adapted from lax-434930 (Apache-2.0)
/-- A branch whose test holds completes within the test and the first arm. -/
lemma branch_true_completesH [Fintype σ] (test : σ → Bool) (A B : Block K Γ σ)
    (w : Word) (bound : ℕ) (s : σ) {d : Data K Γ σ} {post : Data K Γ σ → Prop} {h : ℕ}
    (hd : Good w bound d) (hp : test d.state = true) (hc : CompletesH A w bound s d post h) :
    CompletesH (branch test A B) w bound s d post (h + 1) := by
  apply jump_treeH (branch test A B) w bound s d (.inl d.state)
    (.inr (.inl (A.entry d.state))) hd (by simp [branch, hp])
  have ht := lift_treeH A (branch test A B) (Sum.inr ∘ Sum.inl)
    (by intro q i _; rfl) w bound s s (h₂ := 0) hc
    (next := fun c => ∃ e, (branch test A B).done c.state = some e.state ∧
      (branch test A B).point c.state e = c ∧ Good w bound e ∧ post e) (by
    rintro c ⟨e, hq, hpoint, he, hp'⟩
    exact .leaf (by rw [← hpoint]; exact he)
      ⟨e, hq, congrArg (mapConfig (Sum.inr ∘ Sum.inl)) hpoint, he, hp'⟩)
  exact ht

-- adapted from lax-434930 (Apache-2.0)
/-- A branch whose test fails completes within the test and the second arm. -/
lemma branch_false_completesH [Fintype σ] (test : σ → Bool) (A B : Block K Γ σ)
    (w : Word) (bound : ℕ) (s : σ) {d : Data K Γ σ} {post : Data K Γ σ → Prop} {h : ℕ}
    (hd : Good w bound d) (hp : test d.state = false)
    (hc : CompletesH B w bound s d post h) :
    CompletesH (branch test A B) w bound s d post (h + 1) := by
  apply jump_treeH (branch test A B) w bound s d (.inl d.state)
    (.inr (.inr (B.entry d.state))) hd (by simp [branch, hp])
  have ht := lift_treeH B (branch test A B) (Sum.inr ∘ Sum.inr)
    (by intro q i _; rfl) w bound s s (h₂ := 0) hc
    (next := fun c => ∃ e, (branch test A B).done c.state = some e.state ∧
      (branch test A B).point c.state e = c ∧ Good w bound e ∧ post e) (by
    rintro c ⟨e, hq, hpoint, he, hp'⟩
    exact .leaf (by rw [← hpoint]; exact he)
      ⟨e, hq, congrArg (mapConfig (Sum.inr ∘ Sum.inr)) hpoint, he, hp'⟩)
  exact ht

-- adapted from lax-434930 (Apache-2.0)
/-- A loop whose test fails completes without executing an instruction. -/
lemma loop_false_completesH [Fintype σ] (test : σ → Bool) (B : Block K Γ σ)
    (w : Word) (bound : ℕ) (s : σ) (d : Data K Γ σ) (post : Data K Γ σ → Prop)
    (hd : Good w bound d) (hp : test d.state = false) (he : post d) :
    CompletesH (loop test B) w bound s d post 0 :=
  .leaf hd ⟨d, by simp [loop, Block.point, hp], rfl, hd, he⟩

-- adapted from lax-434930 (Apache-2.0)
/-- A loop whose test holds completes within the body, two jumps, and the rest of the
loop. -/
lemma loop_true_completesH [Fintype σ] (test : σ → Bool) (B : Block K Γ σ)
    (w : Word) (bound : ℕ) (s : σ) {d : Data K Γ σ} {post next : Data K Γ σ → Prop}
    {h₁ h₂ : ℕ} (hd : Good w bound d) (hp : test d.state = true)
    (hbody : CompletesH B w bound s d post h₁)
    (hrest : ∀ e, post e → CompletesH (loop test B) w bound s e next h₂) :
    CompletesH (loop test B) w bound s d next (h₁ + h₂ + 2) := by
  have hmain : TreeH ((loop test B).program s) w bound
      (fun c => ∃ f, (loop test B).done c.state = some f.state ∧
        (loop test B).point c.state f = c ∧ Good w bound f ∧ next f)
      (h₁ + (h₂ + 1) + 1) ((loop test B).point (.inl d.state) d) := by
    apply jump_treeH (loop test B) w bound s d (.inl d.state) (.inr (B.entry d.state))
      hd (by simp [loop, hp])
    apply lift_treeH B (loop test B) Sum.inr
      (by intro q i hq; simp [loop, hq]) w bound s s hbody
    rintro c ⟨e, hq, hpoint, he, hp'⟩
    have hj := jump_treeH (loop test B) w bound s e (.inr c.state) (.inl e.state)
      he (by simp [loop, hq]) (hrest e hp')
    exact congrArg (mapConfig Sum.inr) hpoint ▸ hj
  exact TreeH.mono hmain (by omega)

-- adapted from lax-434930 (Apache-2.0)
/-- A program that terminates within `n` instructions on every branch compiles to a block
that completes within `n` instructions, and whose exits are the results of the executions
of the program. -/
lemma compile_totalT [Fintype σ] {w : Word} {bound : ℕ} {c : Command K Γ σ}
    {d : Data K Γ σ} {n : ℕ} (h : TotalT w bound c d n) (s : σ) :
    CompletesH (compile c) w bound s d (Exec w bound c d) n := by
  induction h with
  | @det code d e n he =>
    obtain ⟨m, hm, hr⟩ := compile_execT he
    apply completesH_le _ w bound s _ hm
    apply completesH_mono _ w bound s (embed_completesH _ w bound s hr)
    intro f hf
    subst f
    exact .det he.exec
  | choose d f hd => exact choose_completesH f w bound s d hd _ (fun b => .choose d f b hd)
  | seq ha hb ih₁ ih₂ =>
    apply sequence_completesH _ _ w bound s ih₁
    intro e he
    exact completesH_mono _ w bound s (ih₂ e he) (fun f hf => .seq he hf)
  | branch_true hp ha ih =>
    apply branch_true_completesH _ _ _ w bound s ha.good hp
    exact completesH_mono _ w bound s ih (fun e he => .branch_true hp he)
  | branch_false hp ha ih =>
    apply branch_false_completesH _ _ _ w bound s ha.good hp
    exact completesH_mono _ w bound s ih (fun e he => .branch_false hp he)
  | loop_false test body d hd hp =>
    exact loop_false_completesH test _ w bound s d _ hd hp (.loop_false test body d hd hp)
  | loop_true hp ha hb ih₁ ih₂ =>
    apply loop_true_completesH _ _ w bound s ha.good hp ih₁
    intro e he
    exact completesH_mono _ w bound s (ih₂ e he) (fun f hf => .loop_true hp he hf)
  | weaken _ hle ih => exact completesH_le _ w bound s ih hle

end Blocks

-- adapted from lax-434930 (Apache-2.0)
/-- If every branch of the program `c` on the input `w` terminates within `N` instructions
and all stacks stay below `bound`, then every computation of the machine of `c` on `w` has
at most `N * (2 * bound + 3) + 1` steps. -/
theorem machine_time [Fintype K] [Fintype Γ] [Fintype σ]
    (c : Command K Γ σ) (initial : σ) (answer : σ → Bool) (w : Word) (bound N : ℕ)
    (ht : TotalT w bound c ⟨initial, 0, fun _ => []⟩ N)
    (n : ℕ) (d : (machine c initial answer).Config)
    (hr : (machine c initial answer).Run w n d) : n ≤ N * (2 * bound + 3) + 1 := by
  let B := compile c
  let P := B.decider initial answer
  let post (a : StackMachine.Config K Γ B.State) : Prop :=
    ∃ e, B.done a.state = some e.state ∧ B.point a.state e = a ∧ Good w bound e ∧
      Exec w bound c ⟨initial, 0, fun _ => []⟩ e
  have hc := compile_totalT ht initial
  have htree : TreeH P w bound post N P.initial := by
    change TreeH (B.program initial) w bound post N
      (B.point (B.entry initial) ⟨initial, 0, fun _ => []⟩) at hc
    exact TreeH.change_program (A := B.program initial) (B := P) rfl hc
  exact compiled_run_le P w bound htree (by
    rintro a ⟨e, he, _, _, _⟩
    exact B.done_halt a.state e.state he _) n d hr

-- adapted from lax-434930 (Apache-2.0)
/-- A program with choices all of whose branches on inputs of length `n` terminate within
`steps n` instructions and keep all stacks below `bound n` decides its language in
nondeterministic time `steps n * (2 * bound n + 3) + 1`. -/
theorem ntime_of_total [Fintype K] [Fintype Γ] [Fintype σ]
    (c : Command K Γ σ) (initial : σ) (answer : σ → Bool) (bound steps : ℕ → ℕ)
    (hb : ∀ n, 0 < bound n) (A : Language)
    (ht : ∀ w, TotalT w (bound w.length) c ⟨initial, 0, fun _ => []⟩ (steps w.length))
    (hc : ∀ w, (∃ e, Exec w (bound w.length) c ⟨initial, 0, fun _ => []⟩ e ∧
      answer e.state = true) ↔ w ∈ A) :
    A ∈ NTIME (fun n => steps n * (2 * bound n + 3) + 1) := by
  refine ⟨machine c initial answer, ?_, ?_⟩
  · intro w
    have hh := machine_total c initial answer w (bound w.length) (hb _) (ht w).total
    exact ⟨hh.1, hh.2.2.trans (hc w)⟩
  · intro w n d hr
    exact machine_time c initial answer w (bound w.length) (steps w.length) (ht w) n d hr

end

end Lax238815Proofs.TimeBridge
