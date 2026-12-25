import Lax434930Proofs.SavitchProofs.StackLanguage

/-!
# Deterministic stack programs with instruction counts

The structured stack language of lax-434930 has a big-step semantics `Exec` without costs.
`ExecT` is the same relation with a bound on the number of instructions that the compiled
block executes: one for an elementary command, one for the jump between the two parts of a
sequence, one for the test of a branch, and two for every round of a loop. The compilation lemmas
are those of `SavitchProofs/StackLanguage.lean` of lax-434930 (Apache-2.0), adapted to
state the length of the path of the compiled block.
-/

namespace Lax238815Proofs.TimeBridge

open Lax434930.PolynomialTime Lax434930.SpaceMachines
open Lax434930Proofs.SavitchProofs Lax434930Proofs.SavitchProofs.MachinePaths
open Lax434930Proofs.SavitchProofs.StackMachine (Program SafeStep Instruction)
open Lax434930Proofs.SavitchProofs.StackLanguage
open scoped Classical

noncomputable section

variable {K Γ σ : Type}

-- adapted from lax-434930 (Apache-2.0)
/-- The command `c` runs on the input `w` from the data `d` to the data `e`, all stacks stay
below `bound`, and the compiled block executes at most `n` instructions. -/
inductive ExecT (w : Word) (bound : ℕ) :
    Command K Γ σ → Data K Γ σ → Data K Γ σ → ℕ → Prop
  | skip (d) (hd : Good w bound d) : ExecT w bound .skip d d 1
  | assign (d) (f : σ → σ) (hd : Good w bound d) :
      ExecT w bound (.assign f) d (assigned d (f d.state)) 1
  | input (d) (f : σ → InputSymbol → σ) (hd : Good w bound d) :
      ExecT w bound (.input f) d (assigned d (f d.state (readInput w d.inputHead))) 1
  | move (d) (f : σ → Move) (hd : Good w bound d) :
      ExecT w bound (.move f) d (moved w d (f d.state)) 1
  | push (d) (k : σ → K) (g : σ → Γ) (hd : Good w bound d)
      (he : Good w bound (pushed d (k d.state) (g d.state))) :
      ExecT w bound (.push k g) d (pushed d (k d.state) (g d.state)) 1
  | pop (d) (k : σ → K) (f : σ → Option Γ → σ) (hd : Good w bound d) :
      ExecT w bound (.pop k f) d (popped d (k d.state) f) 1
  | seq {c₁ c₂ : Command K Γ σ} {d e f : Data K Γ σ} {a b : ℕ} :
      ExecT w bound c₁ d e a → ExecT w bound c₂ e f b →
        ExecT w bound (.seq c₁ c₂) d f (a + b + 1)
  | branch_true {test yes no} {d e : Data K Γ σ} {a : ℕ} :
      test d.state = true → ExecT w bound yes d e a →
        ExecT w bound (.branch test yes no) d e (a + 1)
  | branch_false {test yes no} {d e : Data K Γ σ} {a : ℕ} :
      test d.state = false → ExecT w bound no d e a →
        ExecT w bound (.branch test yes no) d e (a + 1)
  | loop_false (test : σ → Bool) (body) (d : Data K Γ σ) (hd : Good w bound d) :
      test d.state = false → ExecT w bound (.loop test body) d d 0
  | loop_true {test body} {d e f : Data K Γ σ} {a b : ℕ} :
      test d.state = true → ExecT w bound body d e a →
        ExecT w bound (.loop test body) e f b →
        ExecT w bound (.loop test body) d f (a + b + 2)
  | weaken {c : Command K Γ σ} {d e : Data K Γ σ} {a b : ℕ} :
      ExecT w bound c d e a → a ≤ b → ExecT w bound c d e b

namespace ExecT

variable {w : Word} {bound : ℕ} {c : Command K Γ σ} {d e : Data K Γ σ} {n : ℕ}

/-- An execution with an instruction count is an execution. -/
lemma exec (h : ExecT w bound c d e n) : Exec w bound c d e := by
  induction h with
  | skip d hd => exact .skip d hd
  | assign d f hd => exact .assign d f hd
  | input d f hd => exact .input d f hd
  | move d f hd => exact .move d f hd
  | push d k g hd he => exact .push d k g hd he
  | pop d k f hd => exact .pop d k f hd
  | seq _ _ ih₁ ih₂ => exact .seq ih₁ ih₂
  | branch_true ht _ ih => exact .branch_true ht ih
  | branch_false ht _ ih => exact .branch_false ht ih
  | loop_false test body d hd ht => exact .loop_false test body d hd ht
  | loop_true ht _ _ ih₁ ih₂ => exact .loop_true ht ih₁ ih₂
  | weaken _ _ ih => exact ih

/-- The first and the last data of an execution respect the bound. -/
lemma good (h : ExecT w bound c d e n) : Good w bound d ∧ Good w bound e := h.exec.good

/-- A sequence of two executions, with any bound on the sum of the counts. -/
lemma seq' {c₁ c₂ : Command K Γ σ} {d e f : Data K Γ σ} {a b m : ℕ}
    (h₁ : ExecT w bound c₁ d e a) (h₂ : ExecT w bound c₂ e f b) (hm : a + b + 1 ≤ m) :
    ExecT w bound (.seq c₁ c₂) d f m :=
  (ExecT.seq h₁ h₂).weaken hm

end ExecT

/-- Data that respect a bound respect every larger bound. -/
lemma good_mono {w : Word} {bound bound' : ℕ} {d : Data K Γ σ} (hb : bound ≤ bound')
    (h : Good w bound d) : Good w bound' d :=
  ⟨h.1, fun k => (h.2 k).trans_le hb⟩

/-- An execution under a bound is an execution under every larger bound. -/
lemma ExecT.mono_bound {w : Word} {bound bound' : ℕ} {c : Command K Γ σ} {d e : Data K Γ σ}
    {n : ℕ} (hb : bound ≤ bound') (h : ExecT w bound c d e n) : ExecT w bound' c d e n := by
  induction h with
  | skip d hd => exact .skip d (good_mono hb hd)
  | assign d f hd => exact .assign d f (good_mono hb hd)
  | input d f hd => exact .input d f (good_mono hb hd)
  | move d f hd => exact .move d f (good_mono hb hd)
  | push d k g hd he => exact .push d k g (good_mono hb hd) (good_mono hb he)
  | pop d k f hd => exact .pop d k f (good_mono hb hd)
  | seq _ _ ih₁ ih₂ => exact .seq ih₁ ih₂
  | branch_true ht _ ih => exact .branch_true ht ih
  | branch_false ht _ ih => exact .branch_false ht ih
  | loop_false test body d hd ht => exact .loop_false test body d (good_mono hb hd) ht
  | loop_true ht _ _ ih₁ ih₂ => exact .loop_true ht ih₁ ih₂
  | weaken _ hle ih => exact .weaken ih hle

-- adapted from lax-434930 (Apache-2.0)
/-- The compiled block `B` runs from the data `d` to the data `e` in exactly `n` instructions,
under the bound `bound`. -/
def RunsN (B : Block K Γ σ) (w : Word) (bound : ℕ) (d e : Data K Γ σ) (n : ℕ) : Prop :=
  Good w bound d ∧ Good w bound e ∧ ∃ q, B.done q = some e.state ∧
    Path (SafeStep (B.program d.state) w bound) n (B.point (B.entry d.state) d) (B.point q e)

section Blocks

-- The proofs adapted from the library rely on the library's unification setting.
set_option backward.isDefEq.respectTransparency false

-- adapted from lax-434930 (Apache-2.0)
/-- The block of an elementary command runs in one instruction. -/
lemma atomic_runsN [Fintype σ] (op : σ → InputSymbol → Instruction K Γ σ)
    (w : Word) (bound : ℕ) (d e : Data K Γ σ) (hd : Good w bound d) (he : Good w bound e)
    (hs : (Program.mk d.state op (fun _ => false)).step w d = some e) :
    RunsN (atomic op) w bound d e 1 := by
  refine ⟨hd, he, (true, e.state), rfl, ?_⟩
  refine .cons (b := (atomic op).point (true, e.state) e) ⟨?_, hd, he⟩ (.nil _)
  cases hop : op d.state (readInput w d.inputHead) <;>
    simp [Program.step, hop] at hs
  all_goals subst e; simp [Block.program, Block.point, atomic, Program.step, mapInstruction,
    hop, Function.comp_def]

-- adapted from lax-434930 (Apache-2.0)
/-- The block of a sequence runs both parts and one jump between them. -/
lemma sequence_runsN (A B : Block K Γ σ) (w : Word) (bound : ℕ) {d e f : Data K Γ σ}
    {na nb : ℕ} (ha : RunsN A w bound d e na) (hb : RunsN B w bound e f nb) :
    RunsN (sequence A B) w bound d f (na + 1 + nb) := by
  obtain ⟨hd, he, qa, hqa, hna⟩ := ha
  obtain ⟨_, hf, qb, hqb, hnb⟩ := hb
  have hleft := Block.lift_path A (sequence A B) Sum.inl
    (by intro q i hq; simp [StackLanguage.sequence, hq]) w bound d.state d.state hna
  have hright := Block.lift_path B (sequence A B) Sum.inr
    (by intro q i _; rfl) w bound e.state d.state hnb
  have hjoin := Block.jump (sequence A B) w bound d.state e (.inl qa) (.inr (B.entry e.state))
    he (by simp [StackLanguage.sequence, hqa])
  exact ⟨hd, hf, .inr qb, hqb, (hleft.append hjoin).append hright⟩

-- adapted from lax-434930 (Apache-2.0)
/-- The block of a branch whose test holds runs the test and the first arm. -/
lemma branch_true_runsN [Fintype σ] (test : σ → Bool) (A B : Block K Γ σ)
    (w : Word) (bound : ℕ) {d e : Data K Γ σ} {n : ℕ}
    (hp : test d.state = true) (h : RunsN A w bound d e n) :
    RunsN (branch test A B) w bound d e (1 + n) := by
  obtain ⟨hd, he, q, hq, hn⟩ := h
  have hlift := Block.lift_path A (branch test A B) (Sum.inr ∘ Sum.inl)
    (by intro q i _; rfl) w bound d.state d.state hn
  have hstart := Block.jump (branch test A B) w bound d.state d (.inl d.state)
    (.inr (.inl (A.entry d.state))) hd (by simp [branch, hp])
  exact ⟨hd, he, .inr (.inl q), hq, hstart.append hlift⟩

-- adapted from lax-434930 (Apache-2.0)
/-- The block of a branch whose test fails runs the test and the second arm. -/
lemma branch_false_runsN [Fintype σ] (test : σ → Bool) (A B : Block K Γ σ)
    (w : Word) (bound : ℕ) {d e : Data K Γ σ} {n : ℕ}
    (hp : test d.state = false) (h : RunsN B w bound d e n) :
    RunsN (branch test A B) w bound d e (1 + n) := by
  obtain ⟨hd, he, q, hq, hn⟩ := h
  have hlift := Block.lift_path B (branch test A B) (Sum.inr ∘ Sum.inr)
    (by intro q i _; rfl) w bound d.state d.state hn
  have hstart := Block.jump (branch test A B) w bound d.state d (.inl d.state)
    (.inr (.inr (B.entry d.state))) hd (by simp [branch, hp])
  exact ⟨hd, he, .inr (.inr q), hq, hstart.append hlift⟩

-- adapted from lax-434930 (Apache-2.0)
/-- The block of a loop whose test fails executes no instruction. -/
lemma loop_false_runsN [Fintype σ] (test : σ → Bool) (B : Block K Γ σ)
    (w : Word) (bound : ℕ) (d : Data K Γ σ) (hd : Good w bound d)
    (hp : test d.state = false) : RunsN (loop test B) w bound d d 0 :=
  ⟨hd, hd, .inl d.state, by simp [loop, hp], .nil _⟩

-- adapted from lax-434930 (Apache-2.0)
/-- The block of a loop whose test holds runs the body, two jumps, and the rest of the
loop. -/
lemma loop_true_runsN [Fintype σ] (test : σ → Bool) (B : Block K Γ σ)
    (w : Word) (bound : ℕ) {d e f : Data K Γ σ} {n nf : ℕ} (hp : test d.state = true)
    (hbody : RunsN B w bound d e n) (hrest : RunsN (loop test B) w bound e f nf) :
    RunsN (loop test B) w bound d f (((1 + n) + 1) + nf) := by
  obtain ⟨hd, he, q, hq, hn⟩ := hbody
  obtain ⟨_, hf, qf, hqf, hnf⟩ := hrest
  have hlift := Block.lift_path B (loop test B) Sum.inr
    (by intro q i hq; simp [loop, hq]) w bound d.state d.state hn
  have hstart := Block.jump (loop test B) w bound d.state d (.inl d.state)
    (.inr (B.entry d.state)) hd (by simp [loop, hp])
  have hback := Block.jump (loop test B) w bound d.state e (.inr q)
    (.inl e.state) he (by simp [loop, hq])
  exact ⟨hd, hf, qf, hqf, ((hstart.append hlift).append hback).append hnf⟩

-- adapted from lax-434930 (Apache-2.0)
/-- An execution of the library has an exact instruction count: the compiled block runs in
exactly `n` instructions, and `n` is a valid count for `ExecT`. -/
lemma exists_exact [Fintype σ] {w : Word} {bound : ℕ} {c : Command K Γ σ}
    {d e : Data K Γ σ} (h : Exec w bound c d e) :
    ∃ n, ExecT w bound c d e n ∧ RunsN (compile c) w bound d e n := by
  induction h with
  | skip d hd =>
    refine ⟨1, .skip d hd, atomic_runsN _ _ _ _ _ hd hd ?_⟩
    simp [Program.step, Move.apply, Nat.min_eq_left hd.1]
  | assign d f hd =>
    refine ⟨1, .assign d f hd, atomic_runsN _ _ _ d (assigned d (f d.state)) hd hd ?_⟩
    simp [Program.step, assigned, Move.apply, Nat.min_eq_left hd.1]
  | input d f hd =>
    refine ⟨1, .input d f hd, atomic_runsN _ _ _ d
      (assigned d (f d.state (readInput w d.inputHead))) hd hd ?_⟩
    simp [Program.step, assigned, Move.apply, Nat.min_eq_left hd.1]
  | move d f hd =>
    exact ⟨1, .move d f hd,
      atomic_runsN _ _ _ d (moved w d (f d.state)) hd ⟨min_le_right _ _, hd.2⟩ rfl⟩
  | push d k g hd he => exact ⟨1, .push d k g hd he, atomic_runsN _ _ _ _ _ hd he rfl⟩
  | pop d k f hd =>
    exact ⟨1, .pop d k f hd, atomic_runsN _ _ _ _ _ hd ((Exec.pop d k f hd).good.2) rfl⟩
  | seq _ _ ih₁ ih₂ =>
    obtain ⟨a, ha, hra⟩ := ih₁
    obtain ⟨b, hb, hrb⟩ := ih₂
    exact ⟨a + 1 + b, (ExecT.seq ha hb).weaken (by omega), sequence_runsN _ _ _ _ hra hrb⟩
  | branch_true hp _ ih =>
    obtain ⟨a, ha, hra⟩ := ih
    exact ⟨1 + a, (ExecT.branch_true hp ha).weaken (by omega),
      branch_true_runsN _ _ _ _ _ hp hra⟩
  | branch_false hp _ ih =>
    obtain ⟨a, ha, hra⟩ := ih
    exact ⟨1 + a, (ExecT.branch_false hp ha).weaken (by omega),
      branch_false_runsN _ _ _ _ _ hp hra⟩
  | loop_false test body d hd hp =>
    exact ⟨0, .loop_false test body d hd hp, loop_false_runsN test (compile body) _ _ d hd hp⟩
  | loop_true hp _ _ ih₁ ih₂ =>
    obtain ⟨a, ha, hra⟩ := ih₁
    obtain ⟨b, hb, hrb⟩ := ih₂
    exact ⟨((1 + a) + 1) + b, (ExecT.loop_true hp ha hb).weaken (by omega),
      loop_true_runsN _ _ _ _ hp hra hrb⟩

-- adapted from lax-434930 (Apache-2.0)
/-- An execution with at most `n` instructions is a run of the compiled block with at most
`n` instructions. -/
lemma compile_execT [Fintype σ] {w : Word} {bound : ℕ} {c : Command K Γ σ}
    {d e : Data K Γ σ} {n : ℕ} (h : ExecT w bound c d e n) :
    ∃ m ≤ n, RunsN (compile c) w bound d e m := by
  induction h with
  | skip d hd =>
    refine ⟨1, le_rfl, atomic_runsN _ _ _ _ _ hd hd ?_⟩
    simp [Program.step, Move.apply, Nat.min_eq_left hd.1]
  | assign d f hd =>
    refine ⟨1, le_rfl, atomic_runsN _ _ _ d (assigned d (f d.state)) hd hd ?_⟩
    simp [Program.step, assigned, Move.apply, Nat.min_eq_left hd.1]
  | input d f hd =>
    refine ⟨1, le_rfl, atomic_runsN _ _ _ d
      (assigned d (f d.state (readInput w d.inputHead))) hd hd ?_⟩
    simp [Program.step, assigned, Move.apply, Nat.min_eq_left hd.1]
  | move d f hd =>
    exact ⟨1, le_rfl,
      atomic_runsN _ _ _ d (moved w d (f d.state)) hd ⟨min_le_right _ _, hd.2⟩ rfl⟩
  | push d k g hd he => exact ⟨1, le_rfl, atomic_runsN _ _ _ _ _ hd he rfl⟩
  | pop d k f hd =>
    exact ⟨1, le_rfl, atomic_runsN _ _ _ _ _ hd ((Exec.pop d k f hd).good.2) rfl⟩
  | seq _ _ ih₁ ih₂ =>
    obtain ⟨a, ha, hra⟩ := ih₁
    obtain ⟨b, hb, hrb⟩ := ih₂
    exact ⟨a + 1 + b, by omega, sequence_runsN _ _ _ _ hra hrb⟩
  | branch_true hp _ ih =>
    obtain ⟨a, ha, hra⟩ := ih
    exact ⟨1 + a, by omega, branch_true_runsN _ _ _ _ _ hp hra⟩
  | branch_false hp _ ih =>
    obtain ⟨a, ha, hra⟩ := ih
    exact ⟨1 + a, by omega, branch_false_runsN _ _ _ _ _ hp hra⟩
  | loop_false test body d hd hp =>
    exact ⟨0, le_rfl, loop_false_runsN test (compile body) _ _ d hd hp⟩
  | loop_true hp _ _ ih₁ ih₂ =>
    obtain ⟨a, ha, hra⟩ := ih₁
    obtain ⟨b, hb, hrb⟩ := ih₂
    exact ⟨((1 + a) + 1) + b, by omega, loop_true_runsN _ _ _ _ hp hra hrb⟩
  | weaken _ hle ih =>
    obtain ⟨m, hm, hr⟩ := ih
    exact ⟨m, hm.trans hle, hr⟩

end Blocks

end

end Lax238815Proofs.TimeBridge
