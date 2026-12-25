import Lax434930Proofs.InclusionAux.ChoiceProofs.StackCompilation

/-!
# Step counts for the microcode of compiled stack programs

The library lax-434930 compiles a stack program with Boolean choices to a machine with one
work tape: an instruction of the program becomes a walk of the work head from cell `0` to the
top of a stack and back. This file counts the steps of these walks. The relation `Within`
says that every computation branch from a configuration reaches a given set of configurations
within a given number of steps, or stops earlier; it is the library's `ExecutionTree` with a
height and without the bookkeeping of space. The relation and the lemmas on the microcode are
adapted from `ExecutionTree.lean`, `NondeterministicStack.lean`, `StackMicrocode.lean` and
`StackCompilation.lean` in `InclusionAux/ChoiceProofs/` of lax-434930 (Apache-2.0), to carry
the number of steps.
-/

namespace Lax238815Proofs.TimeBridge

open Lax434930.PolynomialTime Lax434930.SpaceMachines
open Lax434930Proofs.SavitchProofs Lax434930Proofs.SavitchProofs.MachinePaths
open Lax434930Proofs.InclusionAux.ChoiceProofs
open Lax434930Proofs.InclusionAux.ChoiceProofs.NondeterministicStack
open scoped Classical

noncomputable section

-- adapted from lax-434930 (Apache-2.0)
/-- On the input `w`, every computation branch of the machine `M` from the configuration `c`
reaches a configuration satisfying `post` within `h` steps, or stops before. -/
inductive Within (M : Machine) (w : Word) (post : M.Config → Prop) : ℕ → M.Config → Prop
  | leaf {h : ℕ} {c : M.Config} : post c → Within M w post h c
  | step {h : ℕ} {c : M.Config} :
      (∀ d, M.Step w c d → Within M w post h d) → Within M w post (h + 1) c

namespace Within

variable {M : Machine} {w : Word} {P : M.Config → Prop} {c : M.Config} {h h' : ℕ}

/-- A bound on the number of steps may be increased. -/
lemma mono (ht : Within M w P h c) (hh : h ≤ h') : Within M w P h' c := by
  induction ht generalizing h' with
  | leaf hp => exact .leaf hp
  | step _ ih =>
    obtain ⟨k, rfl⟩ : ∃ k, h' = k + 1 := ⟨h' - 1, by omega⟩
    exact .step (fun d hd => ih d hd (by omega))

-- adapted from lax-434930 (Apache-2.0)
/-- If every branch from `c` reaches within `h` steps a configuration without successors, then
every computation from `c` has at most `h` steps. -/
lemma path_le (ht : Within M w P h c) (hterm : ∀ d, P d → M.Terminal w d) :
    ∀ (n : ℕ) (d : M.Config), Path (M.Step w) n c d → n ≤ h := by
  induction ht with
  | leaf hp =>
    intro n d hr
    cases hr with
    | nil => exact Nat.zero_le _
    | cons he _ => exact (hterm _ hp _ he).elim
  | step _ ih =>
    intro n d hr
    cases hr with
    | nil => exact Nat.zero_le _
    | cons he hr => exact Nat.succ_le_succ (ih _ he _ _ hr)

end Within

section Microcode

-- The proofs adapted from the library rely on the library's unification setting.
set_option backward.isDefEq.respectTransparency false

variable {K Γ Q : Type} [Fintype K] [Fintype Γ] [Fintype Q]
variable (P : Program K Γ Q) (w : Word) (post : (compile P).Config → Prop)

-- adapted from lax-434930 (Apache-2.0)
/-- A configuration with the same single action under both values of the choice bit takes one
step to the result of that action. -/
lemma within_next {h : ℕ} (c : (compile P).Config)
    (a : Action (StackMachine.Alphabet K Γ) (StackMachine.Control K Γ Q))
    (ha : ∀ b, StackMachine.action (P.resolve b) c.state (readInput w c.inputHead)
      (c.tape c.workHead) = some a)
    (ht : Within (compile P) w post h ((compile P).execute w c a)) :
    Within (compile P) w post (h + 1) c := by
  refine .step ?_
  rintro d ⟨a', ha', rfl⟩
  rcases (mem_transition P _ _ _ _).mp ha' with hh | hh
  · have he : a' = a := Option.some.inj (hh.symm.trans (ha false))
    rw [he]
    exact ht
  · have he : a' = a := Option.some.inj (hh.symm.trans (ha true))
    rw [he]
    exact ht

-- adapted from lax-434930 (Apache-2.0)
/-- The walk of the work head from position `pos` back to cell `0` takes `pos + 1` steps. -/
lemma return_within {h : ℕ} (q : Q) (inputHead pos : ℕ) (store : K → List Γ)
    (hi : inputHead ≤ w.length + 1)
    (ht : Within (compile P) w post h (located P (.dispatch q) inputHead 0 store)) :
    Within (compile P) w post (h + pos + 1) (located P (.back q) inputHead pos store) := by
  induction pos with
  | zero =>
    apply within_next P w post _ ⟨.dispatch q, StackMachine.tape store 0, .stay, .stay⟩
      (by intro b; simp [located, StackMachine.located, StackMachine.tape, StackMachine.action])
    simpa [located, StackMachine.located, Machine.execute, Move.apply, Nat.min_eq_left hi]
      using ht
  | succ pos ih =>
    apply within_next P w post _ ⟨.back q, StackMachine.tape store (pos + 1), .stay, .left⟩
      (by intro b; simp [located, StackMachine.located, StackMachine.tape, StackMachine.action])
    have ih' : Within (compile P) w post (h + (pos + 1))
        (located P (.back q) inputHead pos store) := ih
    simpa [located, StackMachine.located, Machine.execute, Move.apply, Nat.min_eq_left hi]
      using ih'

-- adapted from lax-434930 (Apache-2.0)
/-- A scan of the work head to the right from position `start` to position `stop` takes
`stop - start` steps. -/
lemma scan_within {h : ℕ} (q : StackMachine.Control K Γ Q) (inputHead start stop : ℕ)
    (store : K → List Γ) (hi : inputHead ≤ w.length + 1) (hs : start ≤ stop)
    (ha : ∀ i < stop, ∀ b, StackMachine.action (P.resolve b) q (readInput w inputHead)
      (StackMachine.tape store i) = some ⟨q, StackMachine.tape store i, .stay, .right⟩)
    (ht : Within (compile P) w post h (located P q inputHead stop store)) :
    Within (compile P) w post (h + (stop - start)) (located P q inputHead start store) := by
  induction stop generalizing start h with
  | zero =>
    have : start = 0 := by omega
    subst start
    exact ht
  | succ stop ih =>
    by_cases he : start = stop + 1
    · subst start
      exact ht.mono (by omega)
    · have hh : Within (compile P) w post (h + 1) (located P q inputHead stop store) := by
        apply within_next P w post _ ⟨q, StackMachine.tape store stop, .stay, .right⟩
          (ha stop (by omega))
        simpa [located, StackMachine.located, Machine.execute, Move.apply, Nat.min_eq_left hi]
          using ht
      exact (ih start (by omega) (fun i hi b => ha i (by omega) b) hh).mono (by omega)

-- adapted from lax-434930 (Apache-2.0)
/-- A move of the input head takes one step. -/
lemma move_within {h : ℕ} (q next : Q) (direction : Move) (inputHead : ℕ) (store : K → List Γ)
    (hc : P.code q (readInput w inputHead) = .move direction next)
    (ht : Within (compile P) w post h
      (located P (.dispatch next) (min (direction.apply inputHead) (w.length + 1)) 0 store)) :
    Within (compile P) w post (h + 1) (located P (.dispatch q) inputHead 0 store) := by
  apply within_next P w post _ ⟨.dispatch next, StackMachine.tape store 0, direction, .stay⟩
    (by
      intro b
      simp [located, StackMachine.located, StackMachine.action, Program.resolve, hc,
        Instruction.resolve])
  simpa [located, StackMachine.located, Machine.execute, Move.apply] using ht

-- adapted from lax-434930 (Apache-2.0)
/-- A push onto a stack of height `n` takes at most `2 * n + 3` steps. -/
lemma push_within {h : ℕ} (q next : Q) (inputHead : ℕ) (store : K → List Γ) (k : K) (g : Γ)
    (hi : inputHead ≤ w.length + 1)
    (hc : P.code q (readInput w inputHead) = .push k g next)
    (ht : Within (compile P) w post h
      (located P (.dispatch next) inputHead 0 (Function.update store k (g :: store k)))) :
    Within (compile P) w post (h + (2 * (store k).length + 3))
      (located P (.dispatch q) inputHead 0 store) := by
  have hback := return_within P w post next inputHead ((store k).length - 1)
    (Function.update store k (g :: store k)) hi ht
  have hwrite : Within (compile P) w post (h + ((store k).length - 1) + 1 + 1)
      (located P (.push k g next) inputHead (store k).length store) := by
    apply within_next P w post _
      ⟨.back next, ((StackMachine.tape store (store k).length).1,
        Function.update (StackMachine.tape store (store k).length).2 k (some g)), .stay, .left⟩
      (by intro b; simp [located, StackMachine.located, StackMachine.action, StackMachine.tape])
    convert hback using 1
    simp only [located, StackMachine.located, Machine.execute, Move.apply, Nat.min_eq_left hi]
    congr 1
    exact StackMachine.tape_push store k g
  have hscan := scan_within P w post (.push k g next) inputHead 0 (store k).length store hi
    (Nat.zero_le _) (by
      intro i hi b
      have hir : i < (store k).reverse.length := by simpa using hi
      simp [StackMachine.action, StackMachine.tape, List.getElem?_eq_getElem hir]) hwrite
  have hfirst : Within (compile P) w post
      (h + ((store k).length - 1) + 1 + 1 + ((store k).length - 0) + 1)
      (located P (.dispatch q) inputHead 0 store) := by
    apply within_next P w post _ ⟨.push k g next, StackMachine.tape store 0, .stay, .stay⟩
      (by
        intro b
        simp [located, StackMachine.located, StackMachine.action, Program.resolve, hc,
          Instruction.resolve])
    simpa [located, StackMachine.located, Machine.execute, Move.apply, Nat.min_eq_left hi]
      using hscan
  exact hfirst.mono (by omega)

-- adapted from lax-434930 (Apache-2.0)
/-- A pop from a stack of height `n` takes at most `2 * n + 3` steps. -/
lemma pop_within {h : ℕ} (q : Q) (next : Option Γ → Q) (inputHead : ℕ)
    (store : K → List Γ) (k : K) (hi : inputHead ≤ w.length + 1)
    (hc : P.code q (readInput w inputHead) = .pop k next)
    (ht : Within (compile P) w post h
      (located P (.dispatch (next (store k).head?)) inputHead 0
        (Function.update store k (store k).tail))) :
    Within (compile P) w post (h + (2 * (store k).length + 3))
      (located P (.dispatch q) inputHead 0 store) := by
  have hpop : Within (compile P) w post (h + (2 * (store k).length + 2))
      (located P (.pop k next) inputHead 0 store) := by
    cases hk : store k with
    | nil =>
      have hu : Function.update store k [] = store := by
        rw [← hk, Function.update_eq_self]
      have hone : Within (compile P) w post (h + 1)
          (located P (.pop k next) inputHead 0 store) := by
        apply within_next P w post _
          ⟨.dispatch (next none), StackMachine.tape store 0, .stay, .stay⟩
          (by
            intro b
            simp [located, StackMachine.located, StackMachine.action, StackMachine.tape, hk])
        simpa [located, StackMachine.located, Machine.execute, Move.apply,
          Nat.min_eq_left hi, hk, hu] using ht
      exact hone.mono (by omega)
    | cons g xs =>
      have hback := return_within P w post (next (some g)) inputHead (xs.length - 1)
        (Function.update store k xs) hi
        (by simpa only [hk, List.head?_cons, List.tail_cons] using ht)
      have htake : Within (compile P) w post (h + (xs.length - 1) + 1 + 1)
          (located P (.take k next) inputHead xs.length store) := by
        apply within_next P w post _
          ⟨.back (next (some g)), ((StackMachine.tape store xs.length).1,
            Function.update (StackMachine.tape store xs.length).2 k none), .stay, .left⟩
          (by
            intro b
            simp [located, StackMachine.located, StackMachine.action, StackMachine.tape, hk])
        convert hback using 1
        simp only [located, StackMachine.located, Machine.execute, Move.apply,
          Nat.min_eq_left hi]
        congr 1
        exact StackMachine.tape_pop store k g xs hk
      have hleft : Within (compile P) w post (h + (xs.length - 1) + 1 + 1 + 1)
          (located P (.pop k next) inputHead (store k).length store) := by
        apply within_next P w post _
          ⟨.take k next, StackMachine.tape store (store k).length, .stay, .left⟩
          (by
            intro b
            simp [located, StackMachine.located, StackMachine.action, StackMachine.tape, hk])
        simpa [located, StackMachine.located, Machine.execute, Move.apply,
          Nat.min_eq_left hi, hk] using htake
      have hscan := scan_within P w post (.pop k next) inputHead 0 (store k).length store hi
        (Nat.zero_le _) (by
          intro i hi b
          have hir : i < (store k).reverse.length := by simpa using hi
          simp [StackMachine.action, StackMachine.tape, List.getElem?_eq_getElem hir]) hleft
      rw [hk] at hscan
      exact hscan.mono (by simp only [List.length_cons]; omega)
  have hfirst : Within (compile P) w post (h + (2 * (store k).length + 2) + 1)
      (located P (.dispatch q) inputHead 0 store) := by
    apply within_next P w post _ ⟨.pop k next, StackMachine.tape store 0, .stay, .stay⟩
      (by
        intro b
        simp [located, StackMachine.located, StackMachine.action, Program.resolve, hc,
          Instruction.resolve])
    simpa [located, StackMachine.located, Machine.execute, Move.apply, Nat.min_eq_left hi]
      using hpop
  exact hfirst.mono (by omega)

-- adapted from lax-434930 (Apache-2.0)
/-- A Boolean choice takes one step. -/
lemma choose_within {h : ℕ} (q : Q) (next : Bool → Q) (inputHead : ℕ) (store : K → List Γ)
    (hi : inputHead ≤ w.length + 1)
    (hc : P.code q (readInput w inputHead) = .choose next)
    (ht : ∀ b, Within (compile P) w post h
      (located P (.dispatch (next b)) inputHead 0 store)) :
    Within (compile P) w post (h + 1) (located P (.dispatch q) inputHead 0 store) := by
  let c := located P (.dispatch q) inputHead 0 store
  let a (b : Bool) : Action (StackMachine.Alphabet K Γ) (StackMachine.Control K Γ Q) :=
    ⟨.dispatch (next b), StackMachine.tape store 0, .stay, .stay⟩
  have ha (b : Bool) : StackMachine.action (P.resolve b) c.state (readInput w c.inputHead)
      (c.tape c.workHead) = some (a b) := by
    simp [c, a, located, StackMachine.located, StackMachine.action, Program.resolve, hc,
      Instruction.resolve]
  have he (b : Bool) : Within (compile P) w post h ((compile P).execute w c (a b)) := by
    simpa [c, a, located, StackMachine.located, Machine.execute, Move.apply,
      Nat.min_eq_left hi] using ht b
  refine .step ?_
  rintro d ⟨x, hx, rfl⟩
  rcases (mem_transition P _ _ _ _).mp hx with hh | hh
  · have hxa : x = a false := Option.some.inj (hh.symm.trans (ha false))
    exact hxa ▸ he false
  · have hxa : x = a true := Option.some.inj (hh.symm.trans (ha true))
    exact hxa ▸ he true

-- adapted from lax-434930 (Apache-2.0)
/-- One instruction of the program, executed on stacks of height below `bound`, takes at most
`2 * bound + 3` steps of the compiled machine on every branch. -/
lemma instruction_within {h : ℕ} (bound : ℕ) (c : StackMachine.Config K Γ Q)
    (hc : StackMachine.Good w bound c)
    (ht : ∀ b, ∃ d, (P.resolve b).step w c = some d ∧
      Within (compile P) w post h (encode P d)) :
    Within (compile P) w post (h + (2 * bound + 3)) (encode P c) := by
  rcases c with ⟨q, inputHead, store⟩
  rcases hc with ⟨hi, hs⟩
  cases he : P.code q (readInput w inputHead) with
  | halt =>
    obtain ⟨d, hd, _⟩ := ht false
    simp [StackMachine.Program.step, Program.resolve, Instruction.resolve, he] at hd
  | move direction next =>
    obtain ⟨d, hd, htd⟩ := ht false
    simp only [StackMachine.Program.step, Program.resolve, Instruction.resolve, he,
      Option.some.injEq] at hd
    subst d
    exact (move_within P w post q next direction inputHead store he htd).mono (by omega)
  | push k g next =>
    obtain ⟨d, hd, htd⟩ := ht false
    simp only [StackMachine.Program.step, Program.resolve, Instruction.resolve, he,
      Option.some.injEq] at hd
    subst d
    have hk := hs k
    exact (push_within P w post q next inputHead store k g hi he htd).mono
      (by simp only at hk; omega)
  | pop k next =>
    obtain ⟨d, hd, htd⟩ := ht false
    simp only [StackMachine.Program.step, Program.resolve, Instruction.resolve, he,
      Option.some.injEq] at hd
    subst d
    have hk := hs k
    exact (pop_within P w post q next inputHead store k hi he htd).mono
      (by simp only at hk; omega)
  | choose next =>
    refine (choose_within (h := h) P w post q next inputHead store hi he ?_).mono (by omega)
    intro b
    obtain ⟨d, hd, htd⟩ := ht b
    simp only [StackMachine.Program.step, Program.resolve, Instruction.resolve, he,
      Option.some.injEq, Move.apply, Nat.min_eq_left hi] at hd
    subst d
    exact htd

-- adapted from lax-434930 (Apache-2.0)
/-- The first step of the compiled machine leads to the code of the initial configuration of
the program. -/
lemma init_within {h : ℕ}
    (ht : Within (compile P) w post h (encode P P.initial)) :
    Within (compile P) w post (h + 1) (compile P).initial := by
  apply within_next P w post _ ⟨.dispatch P.start, (true, fun _ => none), .stay, .stay⟩
    (by intro b; rfl)
  convert ht using 1
  simp only [encode, Program.initial, located, StackMachine.located, Machine.execute,
    Machine.initial, compile, Move.apply, Nat.min_eq_left (by omega : 0 ≤ w.length + 1)]
  congr 1
  funext i
  by_cases hi : i = 0 <;> simp [StackMachine.tape, hi]

end Microcode

end

end Lax238815Proofs.TimeBridge
