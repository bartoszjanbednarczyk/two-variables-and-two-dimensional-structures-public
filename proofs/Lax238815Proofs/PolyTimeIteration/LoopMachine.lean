import Lax238815Proofs.PolyTimeClosure

/-!
# A machine that runs a given machine in a loop

The *loop machine* (`LoopMachine.machine`) is built from an arbitrary machine `M`, three
structured stack programs `pre`, `mid` and `fin` on the stacks of `M` and some extra stacks,
and a test on the finite control. It runs

  `pre`; repeat (`M`; `mid`) until the test fails; `fin`.

The machine `M` never touches the extra stacks, and it is run again and again from its initial
state. A configuration in which `M` has halted is a valid start of the next round because of
the definition of a computation, not because of a property of `M`: mathlib's
`TM2OutputsInTime` asks a computation of `M` to end in the configuration `haltList`, in which
the internal state has its initial value and all stacks but the output stack are empty.
The theorem `LoopMachine.outputs` says that the loop machine computes what its parts compute one
after another, in the sum of their times.

The construction follows the sandwich machine of
`Lax238815Proofs.PolyTimeClosure.Sandwich`, whose stack alphabets it uses. The embedding of
`M` (lifted statements and configurations, and the simulation of its steps) is adapted, with
modifications, from `Lax434930Proofs.TM2Composition` of lax-434930 (Apache-2.0), through
`Lax238815Proofs.PolyTimeClosure.Sandwich`.
-/

namespace Lax238815Proofs.PolyTimeIteration

open Turing
open Lax434930Proofs.TM2Bounds

namespace LoopMachine

/- The stack alphabets below are families defined by cases; `simp` rewrites `Function.update`
on such families only with this option. -/
set_option backward.isDefEq.respectTransparency false

open Lax434930Proofs.TM2Composition (single)
open Lax434930Proofs.InclusionAux.TimeCompiler.StackProgram
open Lax238815Proofs.PolyTimeBasics.Sequential (initList_stk_eq_single haltList_stk_eq_single)
open Lax238815Proofs.PolyTimeClosure.Sandwich (Alphabet join update_inl single_inr)

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin FinTM2.Γk₀Fin

variable (M : FinTM2) {J : Type} (Θ : J → Type) {R : Type} [DecidableEq J]
variable (pre mid fin : Program (Alphabet M Θ) (M.σ × R))

/-- The labels of a loop machine: those of the first program, of `M`, of the program run after
every round, the test, and those of the last program. -/
abbrev Label := Labels pre ⊕ (M.Λ ⊕ (Labels mid ⊕ (Unit ⊕ Labels fin)))

/-- The statements of a loop machine. -/
abbrev Stmt := TM2.Stmt (Alphabet M Θ) (Label M Θ pre mid fin) (M.σ × R)

/-- The configurations of a loop machine. -/
abbrev Cfg := TM2.Cfg (Alphabet M Θ) (Label M Θ pre mid fin) (M.σ × R)

-- adapted from lax-434930 (Apache-2.0)
/-- A statement of `M` as a statement of the loop machine; halting becomes a jump to the
program run after every round. -/
def liftStmt : M.Stmt → Stmt M Θ pre mid fin
  | .push k f q => .push (.inl k) (fun v => f v.1) (liftStmt q)
  | .pop k f q => .pop (.inl k) (fun v b => (f v.1 b, v.2)) (liftStmt q)
  | .peek k f q => .peek (.inl k) (fun v b => (f v.1 b, v.2)) (liftStmt q)
  | .load f q => .load (fun v => (f v.1, v.2)) (liftStmt q)
  | .branch f p q => .branch (fun v => f v.1) (liftStmt p) (liftStmt q)
  | .goto f => .goto (fun v => .inr (.inl (f v.1)))
  | .halt => .goto (fun _ => .inr (.inr (.inl (entry mid))))

variable (test : M.σ × R → Bool)

/-- The program of a loop machine: the first program, then `M` and the program run after every
round, repeated as long as the test holds, then the last program. -/
def code : Label M Θ pre mid fin → Stmt M Θ pre mid fin
  | .inl l => compile pre Sum.inl (some (.inr (.inl M.main))) l
  | .inr (.inl l) => liftStmt M Θ pre mid fin (M.m l)
  | .inr (.inr (.inl l)) =>
      compile mid (fun l => .inr (.inr (.inl l))) (some (.inr (.inr (.inr (.inl ()))))) l
  | .inr (.inr (.inr (.inl _))) =>
      .branch test (.goto fun _ => .inr (.inl M.main))
        (.goto fun _ => .inr (.inr (.inr (.inr (entry fin)))))
  | .inr (.inr (.inr (.inr l))) => compile fin (fun l => .inr (.inr (.inr (.inr l)))) none l

/-- The loop machine of `M`, three structured programs on the stacks of `M` and the extra
stacks `J`, and a test, with input and output on extra stacks. -/
def machine [Fintype J] [Fintype R] (input output : J) [Fintype (Θ input)] (r₀ : R) :
    FinTM2 where
  K := M.K ⊕ J
  k₀ := .inr input
  k₁ := .inr output
  Γ := Alphabet M Θ
  Γk₀Fin := ‹Fintype (Θ input)›
  Λ := Label M Θ pre mid fin
  main := .inl (entry pre)
  σ := M.σ × R
  initialState := (M.initialState, r₀)
  m := code M Θ pre mid fin test

/-- A configuration of `M` as a configuration of the loop machine, with a register value and
the contents of the extra stacks. -/
def liftCfg (r : R) (e : (j : J) → List (Θ j)) (c : M.Cfg) : Cfg M Θ pre mid fin where
  l := some (c.l.elim (.inr (.inr (.inl (entry mid)))) (fun l => .inr (.inl l)))
  var := (c.var, r)
  stk := join M Θ c.stk e

-- adapted from lax-434930 (Apache-2.0)
/-- Executing a translated statement of `M` gives the embedding of the result of the original
statement, whatever the register and the extra stacks hold. -/
theorem lift_stepAux (r : R) (e : (j : J) → List (Θ j)) (q : M.Stmt) (v : M.σ)
    (s : (k : M.K) → List (M.Γ k)) :
    TM2.stepAux (liftStmt M Θ pre mid fin q) (v, r) (join M Θ s e) =
      liftCfg M Θ pre mid fin r e (TM2.stepAux q v s) := by
  induction q generalizing v s with
  | push k f q ih => simpa only [liftStmt, TM2.stepAux, update_inl] using! ih v _
  | pop k f q ih =>
      simpa only [liftStmt, TM2.stepAux, join, update_inl] using! ih (f v (s k).head?) _
  | peek k f q ih => exact ih _ _
  | load f q ih => exact ih _ _
  | branch f p q ihp ihq => cases hf : f v <;> simp [liftStmt, TM2.stepAux, hf, ihp, ihq]
  | goto f => rfl
  | halt => rfl

-- adapted from lax-434930 (Apache-2.0)
/-- The loop machine simulates every step of `M` on embedded configurations of `M`. -/
theorem lift_step [Fintype J] [Fintype R] (input output : J) [Fintype (Θ input)] (r₀ r : R)
    (e : (j : J) → List (Θ j)) {c c' : M.Cfg} (h : M.step c = some c') :
    (machine M Θ pre mid fin test input output r₀).step (liftCfg M Θ pre mid fin r e c) =
      some (liftCfg M Θ pre mid fin r e c') := by
  cases c with
  | mk l v s =>
      cases l with
      | none => simp [FinTM2.step, TM2.step] at h
      | some l =>
          have hd : TM2.stepAux (M.m l) v s = c' := Option.some.inj h
          rw [← hd]
          exact congrArg some (lift_stepAux M Θ pre mid fin r e (M.m l) v s)

/-- One round of a loop machine. If `M` outputs `ys` on `xs` within `t` steps and the program
run after every round turns `ys` into `xs'` and the register `r` into `r'` in `b` steps, then
from the start of `M` on `xs` the loop machine reaches, within `t + b + 1` steps, the start of
`M` on `xs'` if the test holds for `r'`, and the start of the last program otherwise. -/
theorem round_runs [Fintype J] [Fintype R] (input output : J) [Fintype (Θ input)] (r₀ r r' : R)
    {xs xs' : List (M.Γ M.k₀)} {ys : List (M.Γ M.k₁)} {e : (j : J) → List (Θ j)} {t b : ℕ}
    (hM : TM2OutputsInTime M xs (some ys) t)
    (hmid : Executes mid ⟨(M.initialState, r), join M Θ (single M.Γ M.k₁ ys) e⟩
      ⟨(M.initialState, r'), join M Θ (single M.Γ M.k₀ xs') e⟩ b) :
    ∃ τ ≤ t + b + 1,
      Runs (code M Θ pre mid fin test) (some (.inr (.inl M.main)))
        ⟨(M.initialState, r), join M Θ (single M.Γ M.k₀ xs) e⟩
        (some (if test (M.initialState, r') then .inr (.inl M.main)
          else .inr (.inr (.inr (.inr (entry fin))))))
        ⟨(M.initialState, r'), join M Θ (single M.Γ M.k₀ xs') e⟩ τ := by
  let T := machine M Θ pre mid fin test input output r₀
  have h₁ := lift_run M.step T.step (liftCfg M Θ pre mid fin r e)
    (fun _ _ h => lift_step M Θ pre mid fin test input output r₀ r e h) hM.steps
    hM.evals_in_steps
  have h₂ : Runs (code M Θ pre mid fin test) (some (.inr (.inr (.inl (entry mid))))) _
      (some (.inr (.inr (.inr (.inl ()))))) _ b :=
    compile_correct hmid (code M Θ pre mid fin test) (fun l => .inr (.inr (.inl l)))
      (some (.inr (.inr (.inr (.inl ()))))) (fun _ => rfl)
  have h₃ : Runs (code M Θ pre mid fin test) (some (.inr (.inr (.inr (.inl ())))))
      ⟨(M.initialState, r'), join M Θ (single M.Γ M.k₀ xs') e⟩
      (some (if test (M.initialState, r') then .inr (.inl M.main)
        else .inr (.inr (.inr (.inr (entry fin))))))
      ⟨(M.initialState, r'), join M Θ (single M.Γ M.k₀ xs') e⟩ 1 := by
    apply runs_one
    cases ht : test (M.initialState, r') <;> simp [code, TM2.stepAux, ht, config]
  have e₁ : config (some (.inr (.inl M.main)))
      ⟨(M.initialState, r), join M Θ (single M.Γ M.k₀ xs) e⟩ =
      liftCfg M Θ pre mid fin r e (initList M xs) := by
    rw [liftCfg, initList_stk_eq_single]
    rfl
  have e₂ : liftCfg M Θ pre mid fin r e (haltList M ys) =
      config (some (.inr (.inr (.inl (entry mid)))))
        ⟨(M.initialState, r), join M Θ (single M.Γ M.k₁ ys) e⟩ := by
    rw [liftCfg, haltList_stk_eq_single]
    rfl
  unfold Runs at h₂ h₃ ⊢
  rw [← e₂] at h₂
  rw [e₁]
  refine ⟨hM.steps + b + 1, ?_, append_run T.step (append_run T.step h₁ h₂) h₃⟩
  have := hM.steps_le_m
  omega

/-- A loop machine computes what its parts compute one after another. Let `r₀` be the initial
value of the register and `e` a choice of contents for the extra stacks. Suppose that

* the first program, started with the register `r₀`, the input `u` on the extra stack `input`
  and all other stacks empty, ends with the register `r 0`, the word `x 0` on the input stack
  of `M`, the other stacks of `M` empty and the contents `e` on the extra stacks;
* for every `i ≤ n` the machine `M` outputs `y i` on `x i`, and the program run after every
  round, started with the register `r i`, the word `y i` on the output stack of `M`, the other
  stacks of `M` empty and the contents `e` on the extra stacks, ends with the register
  `r (i + 1)`, the word `x (i + 1)` on the input stack of `M`, the other stacks of `M` empty
  and again the contents `e` on the extra stacks, in at most `B` steps for the two and the
  test together;
* the test holds for `r 1`, …, `r n` and fails for `r (n + 1)`;
* the last program, started with the register `r (n + 1)`, the word `x (n + 1)` on the input
  stack of `M`, the other stacks of `M` empty and the contents `e` on the extra stacks, ends
  with the register `r₀` again, the output `v` on the extra stack `output` and all other
  stacks empty.

Each of the three programs starts and ends with the internal state of `M` at its initial
value. Then the loop machine outputs `v` on `u` within `a + (n + 1) * B + c` steps, where `a`
and `c` are the times of the first and the last program. -/
theorem outputs [Fintype J] [Fintype R] (input output : J) [Fintype (Θ input)] (r₀ : R)
    {u : List (Θ input)} {v : List (Θ output)} (n : ℕ) (x : ℕ → List (M.Γ M.k₀))
    (y : ℕ → List (M.Γ M.k₁)) (r : ℕ → R) {e : (j : J) → List (Θ j)} {a c B : ℕ}
    (hpre : Executes pre ⟨(M.initialState, r₀), join M Θ (fun _ => []) (single Θ input u)⟩
      ⟨(M.initialState, r 0), join M Θ (single M.Γ M.k₀ (x 0)) e⟩ a)
    (hround : ∀ i ≤ n, ∃ t b, t + b + 1 ≤ B ∧
      Nonempty (TM2OutputsInTime M (x i) (some (y i)) t) ∧
      Executes mid ⟨(M.initialState, r i), join M Θ (single M.Γ M.k₁ (y i)) e⟩
        ⟨(M.initialState, r (i + 1)), join M Θ (single M.Γ M.k₀ (x (i + 1))) e⟩ b)
    (htest : ∀ i < n, test (M.initialState, r (i + 1)) = true)
    (hstop : test (M.initialState, r (n + 1)) = false)
    (hfin : Executes fin
      ⟨(M.initialState, r (n + 1)), join M Θ (single M.Γ M.k₀ (x (n + 1))) e⟩
      ⟨(M.initialState, r₀), join M Θ (fun _ => []) (single Θ output v)⟩ c) :
    Nonempty (TM2OutputsInTime (machine M Θ pre mid fin test input output r₀) u (some v)
      (a + (n + 1) * B + c)) := by
  let T := machine M Θ pre mid fin test input output r₀
  have h₁ : Runs (code M Θ pre mid fin test) (some (.inl (entry pre))) _
      (some (.inr (.inl M.main))) _ a :=
    compile_correct hpre (code M Θ pre mid fin test) Sum.inl (some (.inr (.inl M.main)))
      (fun _ => rfl)
  have hloop : ∀ k ≤ n, ∃ τ ≤ k * B,
      Runs (code M Θ pre mid fin test) (some (.inr (.inl M.main)))
        ⟨(M.initialState, r 0), join M Θ (single M.Γ M.k₀ (x 0)) e⟩
        (some (.inr (.inl M.main)))
        ⟨(M.initialState, r k), join M Θ (single M.Γ M.k₀ (x k)) e⟩ τ := by
    intro k
    induction k with
    | zero => exact fun _ => ⟨0, by omega, rfl⟩
    | succ k ih =>
        intro hk
        obtain ⟨τ, hτ, hrun⟩ := ih (by omega)
        obtain ⟨t, b, hB, ⟨hM⟩, hmid⟩ := hround k (by omega)
        obtain ⟨τ', hτ', hrun'⟩ := round_runs M Θ pre mid fin test input output r₀ (r k)
          (r (k + 1)) hM hmid
        rw [htest k (by omega), if_pos rfl] at hrun'
        refine ⟨τ + τ', ?_, runs_trans hrun hrun'⟩
        rw [Nat.succ_mul]
        omega
  obtain ⟨τ, hτ, h₂⟩ := hloop n le_rfl
  obtain ⟨t, b, hB, ⟨hM⟩, hmid⟩ := hround n le_rfl
  obtain ⟨τ', hτ', h₃⟩ := round_runs M Θ pre mid fin test input output r₀ (r n) (r (n + 1))
    hM hmid
  rw [hstop, if_neg (by simp)] at h₃
  have h₄ : Runs (code M Θ pre mid fin test) (some (.inr (.inr (.inr (.inr (entry fin)))))) _
      none _ c :=
    compile_correct hfin (code M Θ pre mid fin test) (fun l => .inr (.inr (.inr (.inr l))))
      none (fun _ => rfl)
  have e₀ : initList T u = config (some (.inl (entry pre)))
      ⟨(M.initialState, r₀), join M Θ (fun _ => []) (single Θ input u)⟩ := by
    apply cfg_ext
    · rfl
    · rfl
    · exact (initList_stk_eq_single T u).trans (single_inr M Θ input u)
  have e₃ : haltList T v = config none
      ⟨(M.initialState, r₀), join M Θ (fun _ => []) (single Θ output v)⟩ := by
    apply cfg_ext
    · rfl
    · rfl
    · exact (haltList_stk_eq_single T v).trans (single_inr M Θ output v)
  have hfull := runs_trans (runs_trans (runs_trans h₁ h₂) h₃) h₄
  unfold Runs at hfull
  rw [← e₀, ← e₃] at hfull
  refine ⟨⟨⟨a + τ + τ' + c, hfull⟩, ?_⟩⟩
  change a + τ + τ' + c ≤ a + (n + 1) * B + c
  rw [Nat.succ_mul]
  omega

end LoopMachine

end Lax238815Proofs.PolyTimeIteration
