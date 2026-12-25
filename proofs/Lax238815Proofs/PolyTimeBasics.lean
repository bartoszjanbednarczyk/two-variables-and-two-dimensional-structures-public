import Lax238815.PolynomialTime
import Lax434930Proofs.PolynomialComposition
import Lax434930Proofs.InclusionAux.TimeCompiler.StackProgram

/-!
# Basic facts about polynomial-time computable functions

Functions computable in polynomial time, in the sense of `Lax238815.PolynomialTime.PolyTime`,
contain the identity, the constant functions, the letter-to-letter maps and the reversal, and
are closed under composition; their outputs are polynomially long. Hence polynomial-time
reducibility is reflexive and transitive, and hardness for a class is inherited along
reductions.

Composition is proved for mathlib's `Turing.TM2ComputableInPolyTime` with arbitrary alphabets
and encodings (`computableInPolyTime_comp`). The machine runs the first machine, moves its
output to the input stack of the second one through a buffer stack, and runs the second
machine. The concrete functions are given by structured stack programs, compiled to machines
by lax-434930.

Parts of this file are adapted, with modifications, from lax-434930 (Apache-2.0): the
composed machine generalises that of `Lax434930Proofs.TM2Composition`, whose intermediate
alphabet is binary; the transfer loops follow `Lax434930Proofs.TM2Transfer`; the proof of
`computableInPolyTime_comp` follows `Lax434930Proofs.PolynomialComposition.comp`; and the
stack programs `clear` and `transfer` follow `StackClear` and `StackTransfer` of
`Lax434930Proofs.InclusionAux.TimeCompiler`.
-/

namespace Lax238815Proofs.PolyTimeBasics

open Turing Polynomial
open Lax238815.PolynomialTime Lax434930.PolynomialTime
open Lax434930Proofs.TM2Bounds

namespace Sequential

/- The stack alphabets below are families defined by cases; `simp` rewrites `Function.update`
on such families only with this option. -/
set_option backward.isDefEq.respectTransparency false

open Lax434930Proofs.TM2Composition (single single_same single_nil update_single)

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin FinTM2.Γk₀Fin

variable (M N : FinTM2)

/-- The stacks of the sequential composition: those of `M`, those of `N`, and a buffer. -/
abbrev Key := M.K ⊕ (N.K ⊕ Unit)

/-- The labels of the sequential composition: those of `M`, two transfer loops, those of `N`. -/
abbrev Label := M.Λ ⊕ (Bool ⊕ N.Λ)

/-- The states of the sequential composition, with a register for one letter in transit. -/
abbrev State := M.σ × (N.σ × Option (N.Γ N.k₀))

/-- The stack alphabets of the sequential composition; the buffer holds input letters
of `N`. -/
def Alphabet : Key M N → Type
  | .inl k => M.Γ k
  | .inr (.inl k) => N.Γ k
  | .inr (.inr _) => N.Γ N.k₀

/-- The configurations of the sequential composition. -/
abbrev Cfg := TM2.Cfg (Alphabet M N) (Label M N) (State M N)

/-- The statements of the sequential composition. -/
abbrev Stmt := TM2.Stmt (Alphabet M N) (Label M N) (State M N)

/-- The stacks of `M`, the stacks of `N` and the buffer, put together. -/
def joinedStacks (s : (k : M.K) → List (M.Γ k)) (t : (k : N.K) → List (N.Γ k))
    (tmp : List (N.Γ N.k₀)) : (k : Key M N) → List (Alphabet M N k)
  | .inl k => s k
  | .inr (.inl k) => t k
  | .inr (.inr _) => tmp

/-- Updating a stack of `M` in the joined stacks is updating it among the stacks of `M`. -/
theorem update_left (s : (k : M.K) → List (M.Γ k)) (t : (k : N.K) → List (N.Γ k))
    (tmp : List (N.Γ N.k₀)) (k : M.K) (xs : List (M.Γ k)) :
    Function.update (joinedStacks M N s t tmp) (.inl k) xs =
      joinedStacks M N (Function.update s k xs) t tmp := by
  funext j
  cases j with
  | inl j => by_cases hj : j = k <;> simp_all [joinedStacks]
  | inr j => cases j <;> simp [joinedStacks]

/-- Updating a stack of `N` in the joined stacks is updating it among the stacks of `N`. -/
theorem update_right (s : (k : M.K) → List (M.Γ k)) (t : (k : N.K) → List (N.Γ k))
    (tmp : List (N.Γ N.k₀)) (k : N.K) (xs : List (N.Γ k)) :
    Function.update (joinedStacks M N s t tmp) (.inr (.inl k)) xs =
      joinedStacks M N s (Function.update t k xs) tmp := by
  funext j
  cases j with
  | inl j => simp [joinedStacks]
  | inr j =>
      cases j with
      | inl j => by_cases hj : j = k <;> simp_all [joinedStacks]
      | inr j => simp [joinedStacks]

/-- Updating the buffer in the joined stacks replaces the buffer. -/
theorem update_tmp (s : (k : M.K) → List (M.Γ k)) (t : (k : N.K) → List (N.Γ k))
    (tmp xs : List (N.Γ N.k₀)) :
    Function.update (joinedStacks M N s t tmp) (.inr (.inr ())) xs =
      joinedStacks M N s t xs := by
  funext j
  cases j with
  | inl j => simp [joinedStacks]
  | inr j => cases j <;> simp [joinedStacks]

/-- A statement of `M` as a statement of the composition; halting becomes a jump to the
first transfer loop. -/
def leftStmt : M.Stmt → Stmt M N
  | .push k f q => .push (.inl k) (fun v => f v.1) (leftStmt q)
  | .pop k f q => .pop (.inl k) (fun v b => (f v.1 b, v.2)) (leftStmt q)
  | .peek k f q => .peek (.inl k) (fun v b => (f v.1 b, v.2)) (leftStmt q)
  | .load f q => .load (fun v => (f v.1, v.2)) (leftStmt q)
  | .branch f p q => .branch (fun v => f v.1) (leftStmt p) (leftStmt q)
  | .goto f => .goto (fun v => .inl (f v.1))
  | .halt => .goto (fun _ => .inr (.inl false))

/-- A statement of `N` as a statement of the composition. -/
def rightStmt : N.Stmt → Stmt M N
  | .push k f q => .push (.inr (.inl k)) (fun v => f v.2.1) (rightStmt q)
  | .pop k f q => .pop (.inr (.inl k)) (fun v b => (v.1, f v.2.1 b, v.2.2)) (rightStmt q)
  | .peek k f q => .peek (.inr (.inl k)) (fun v b => (v.1, f v.2.1 b, v.2.2)) (rightStmt q)
  | .load f q => .load (fun v => (v.1, f v.2.1, v.2.2)) (rightStmt q)
  | .branch f p q => .branch (fun v => f v.2.1) (rightStmt p) (rightStmt q)
  | .goto f => .goto (fun v => .inr (.inr (f v.2.1)))
  | .halt => .halt

/-- A configuration of `M` as a configuration of the composition. -/
def leftCfg (c : M.Cfg) : Cfg M N where
  l := some (c.l.elim (.inr (.inl false)) Sum.inl)
  var := (c.var, N.initialState, none)
  stk := joinedStacks M N c.stk (fun _ => []) []

/-- A configuration of `N` as a configuration of the composition. -/
def rightCfg (c : N.Cfg) : Cfg M N where
  l := c.l.map (fun l => .inr (.inr l))
  var := (M.initialState, c.var, none)
  stk := joinedStacks M N (fun _ => []) c.stk []

/-- Executing a translated statement of `M` on the embedding of a configuration of `M` gives
the embedding of the result of the original statement. -/
theorem left_stepAux (q : M.Stmt) (v : M.σ) (s : (k : M.K) → List (M.Γ k)) :
    TM2.stepAux (leftStmt M N q) (v, N.initialState, none)
      (joinedStacks M N s (fun _ => []) []) = leftCfg M N (TM2.stepAux q v s) := by
  induction q generalizing v s with
  | push k f q ih => simpa only [leftStmt, TM2.stepAux, update_left] using! ih v _
  | pop k f q ih =>
      simpa only [leftStmt, TM2.stepAux, joinedStacks, update_left] using! ih (f v (s k).head?) _
  | peek k f q ih => exact ih _ _
  | load f q ih => exact ih _ _
  | branch f p q ihp ihq => cases hf : f v <;> simp [leftStmt, TM2.stepAux, hf, ihp, ihq]
  | goto f => rfl
  | halt => rfl

/-- Executing a translated statement of `N` on the embedding of a configuration of `N` gives
the embedding of the result of the original statement. -/
theorem right_stepAux (q : N.Stmt) (v : N.σ) (s : (k : N.K) → List (N.Γ k)) :
    TM2.stepAux (rightStmt M N q) (M.initialState, v, none)
      (joinedStacks M N (fun _ => []) s []) = rightCfg M N (TM2.stepAux q v s) := by
  induction q generalizing v s with
  | push k f q ih => simpa only [rightStmt, TM2.stepAux, update_right] using! ih v _
  | pop k f q ih =>
      simpa only [rightStmt, TM2.stepAux, joinedStacks, update_right] using!
        ih (f v (s k).head?) _
  | peek k f q ih => exact ih _ _
  | load f q ih => exact ih _ _
  | branch f p q ihp ihq => cases hf : f v <;> simp [rightStmt, TM2.stepAux, hf, ihp, ihq]
  | goto f => rfl
  | halt => rfl

variable (e : M.Γ M.k₁ → N.Γ N.k₀)

/-- One round of the first transfer loop: move the top output letter of `M`, translated by
`e`, to the buffer, or leave the loop if the output stack is empty. -/
def firstTransfer (d : N.Γ N.k₀) : Stmt M N :=
  .pop (.inl M.k₁) (fun v b => (v.1, v.2.1, b.map e))
    (.branch (fun v => v.2.2.isSome)
      (.push (.inr (.inr ())) (fun v => v.2.2.getD d)
        (.load (fun v => (v.1, v.2.1, none)) (.goto (fun _ => .inr (.inl false)))))
      (.goto (fun _ => .inr (.inl true))))

/-- One round of the second transfer loop: move the top letter of the buffer to the input
stack of `N`, or start `N` if the buffer is empty. -/
def secondTransfer (d : N.Γ N.k₀) : Stmt M N :=
  .pop (.inr (.inr ())) (fun v b => (v.1, v.2.1, b))
    (.branch (fun v => v.2.2.isSome)
      (.push (.inr (.inl N.k₀)) (fun v => v.2.2.getD d)
        (.load (fun v => (v.1, v.2.1, none)) (.goto (fun _ => .inr (.inl true)))))
      (.goto (fun _ => .inr (.inr N.main))))

/-- The program of the composition. If the input alphabet of `N` has a letter `d`, the output
of `M` is moved to the input stack of `N` by two transfer loops; otherwise `N` is started at
once. -/
def code (d : Option (N.Γ N.k₀)) : Label M N → Stmt M N
  | .inl l => leftStmt M N (M.m l)
  | .inr (.inl false) => d.elim (.goto fun _ => .inr (.inr N.main)) (firstTransfer M N e)
  | .inr (.inl true) => d.elim .halt (secondTransfer M N)
  | .inr (.inr l) => rightStmt M N (N.m l)

/-- The sequential composition of `M` and `N`: run `M`, hand its output, translated letter by
letter by `e`, to `N` as input, and run `N`. -/
def machine (d : Option (N.Γ N.k₀)) : FinTM2 where
  K := Key M N
  k₀ := .inl M.k₀
  k₁ := .inr (.inl N.k₁)
  Γ := Alphabet M N
  Γk₀Fin := M.Γk₀Fin
  Λ := Label M N
  main := .inl M.main
  σ := State M N
  initialState := (M.initialState, N.initialState, none)
  m := code M N e d

/-- The composition simulates every step of `M` on embedded configurations of `M`. -/
theorem left_step (d : Option (N.Γ N.k₀)) {c c' : M.Cfg} (h : M.step c = some c') :
    (machine M N e d).step (leftCfg M N c) = some (leftCfg M N c') := by
  cases c with
  | mk l v s =>
      cases l with
      | none => simp [FinTM2.step, TM2.step] at h
      | some l =>
          have hd : TM2.stepAux (M.m l) v s = c' := Option.some.inj h
          rw [← hd]
          exact congrArg some (left_stepAux M N (M.m l) v s)

/-- The composition simulates every step of `N` on embedded configurations of `N`. -/
theorem right_step (d : Option (N.Γ N.k₀)) {c c' : N.Cfg} (h : N.step c = some c') :
    (machine M N e d).step (rightCfg M N c) = some (rightCfg M N c') := by
  cases c with
  | mk l v s =>
      cases l with
      | none => simp [FinTM2.step, TM2.step] at h
      | some l =>
          have hd : TM2.stepAux (N.m l) v s = c' := Option.some.inj h
          rw [← hd]
          exact congrArg some (right_stepAux M N (N.m l) v s)

/-- The configuration at the head of the first transfer loop. -/
def firstCfg (xs : List (M.Γ M.k₁)) (tmp : List (N.Γ N.k₀)) : Cfg M N where
  l := some (.inr (.inl false))
  var := (M.initialState, N.initialState, none)
  stk := joinedStacks M N (single M.Γ M.k₁ xs) (fun _ => []) tmp

/-- The configuration at the head of the second transfer loop. -/
def secondCfg (tmp ys : List (N.Γ N.k₀)) : Cfg M N where
  l := some (.inr (.inl true))
  var := (M.initialState, N.initialState, none)
  stk := joinedStacks M N (fun _ => []) (single N.Γ N.k₀ ys) tmp

/-- A round of the first transfer loop moves the top letter `x` of the output of `M` to the
buffer, as `e x`. -/
theorem first_cons (d : N.Γ N.k₀) (x : M.Γ M.k₁) (xs : List (M.Γ M.k₁))
    (tmp : List (N.Γ N.k₀)) :
    (machine M N e (some d)).step (firstCfg M N (x :: xs) tmp) =
      some (firstCfg M N xs (e x :: tmp)) := by
  simp [FinTM2.step, machine, code, firstTransfer, firstCfg, TM2.step, TM2.stepAux,
    update_left, update_tmp, joinedStacks, single, List.head?, List.tail]

/-- When the output stack of `M` is empty, the first transfer loop passes control to the
second one. -/
theorem first_nil (d : N.Γ N.k₀) (tmp : List (N.Γ N.k₀)) :
    (machine M N e (some d)).step (firstCfg M N [] tmp) = some (secondCfg M N tmp []) := by
  simp [FinTM2.step, machine, code, firstTransfer, firstCfg, secondCfg, TM2.step, TM2.stepAux,
    update_left, joinedStacks, single, List.head?, List.tail]

/-- A round of the second transfer loop moves the top letter of the buffer to the input stack
of `N`. -/
theorem second_cons (d b : N.Γ N.k₀) (tmp ys : List (N.Γ N.k₀)) :
    (machine M N e (some d)).step (secondCfg M N (b :: tmp) ys) =
      some (secondCfg M N tmp (b :: ys)) := by
  simp [FinTM2.step, machine, code, secondTransfer, secondCfg, TM2.step, TM2.stepAux,
    update_right, update_tmp, joinedStacks, single, List.head?, List.tail]

/-- In the initial configuration of a machine only the input stack may be non-empty. -/
theorem initList_stk_eq_single (ys : List (N.Γ N.k₀)) :
    (initList N ys).stk = single N.Γ N.k₀ ys := by
  funext k
  by_cases hk : k = N.k₀
  · subst k; simp [initList]
  · simp [initList, single, hk]

/-- In the halting configuration for an output only the output stack may be non-empty. -/
theorem haltList_stk_eq_single (xs : List (M.Γ M.k₁)) :
    (haltList M xs).stk = single M.Γ M.k₁ xs := by
  funext k
  by_cases hk : k = M.k₁
  · subst k; simp [haltList]
  · simp [haltList, single, hk]

/-- The embedding of the initial configuration of `N` on the input `ys`, spelled out. -/
theorem rightCfg_initList (ys : List (N.Γ N.k₀)) :
    rightCfg M N (initList N ys) =
      ⟨some (.inr (.inr N.main)), (M.initialState, N.initialState, none),
        joinedStacks M N (fun _ => []) (single N.Γ N.k₀ ys) []⟩ := by
  rw [rightCfg, initList_stk_eq_single]
  rfl

/-- When the buffer is empty, the second transfer loop starts `N` on the word it has put on
the input stack of `N`. -/
theorem second_nil (d : N.Γ N.k₀) (ys : List (N.Γ N.k₀)) :
    (machine M N e (some d)).step (secondCfg M N [] ys) =
      some (rightCfg M N (initList N ys)) := by
  rw [rightCfg_initList]
  simp [FinTM2.step, machine, code, secondTransfer, secondCfg,
    TM2.step, TM2.stepAux, update_tmp, joinedStacks]

/-- The first transfer loop moves the output `xs` of `M`, translated by `e` and reversed, on
top of the buffer in `|xs| + 1` steps. -/
theorem first_run (d : N.Γ N.k₀) (xs : List (M.Γ M.k₁)) (tmp : List (N.Γ N.k₀)) :
    (fun c : Option (Cfg M N) => c.bind (machine M N e (some d)).step)^[xs.length + 1]
      (some (firstCfg M N xs tmp)) =
      some (secondCfg M N ((xs.map e).reverse ++ tmp) []) := by
  induction xs generalizing tmp with
  | nil => simpa using first_nil M N e d tmp
  | cons x xs ih =>
      rw [List.length_cons, Nat.add_assoc, Function.iterate_succ_apply, Option.bind_some,
        first_cons, ih]
      simp

/-- The second transfer loop moves the buffer, reversed, on top of the input stack of `N` and
starts `N`, in `|tmp| + 1` steps. -/
theorem second_run (d : N.Γ N.k₀) (tmp ys : List (N.Γ N.k₀)) :
    (fun c : Option (Cfg M N) => c.bind (machine M N e (some d)).step)^[tmp.length + 1]
      (some (secondCfg M N tmp ys)) =
      some (rightCfg M N (initList N (tmp.reverse ++ ys))) := by
  induction tmp generalizing ys with
  | nil => simpa using second_nil M N e d ys
  | cons b tmp ih =>
      rw [List.length_cons, Nat.add_assoc, Function.iterate_succ_apply, Option.bind_some,
        second_cons, ih]
      simp

/-- The embedding of the halting configuration of `M` with output `xs` is the configuration at
the head of the first transfer loop with empty buffer. -/
theorem left_halt (xs : List (M.Γ M.k₁)) :
    leftCfg M N (haltList M xs) = firstCfg M N xs [] := by
  rw [leftCfg, haltList_stk_eq_single]
  rfl

/-- With a letter at hand, the two transfer loops take `2 * |xs| + 2` steps from the halting
configuration of `M` with output `xs` to the initial configuration of `N` on the
translation of `xs`. -/
theorem transfer_run_some (d : N.Γ N.k₀) (xs : List (M.Γ M.k₁)) :
    (fun c : Option (Cfg M N) => c.bind (machine M N e (some d)).step)^[2 * xs.length + 2]
      (some (leftCfg M N (haltList M xs))) =
      some (rightCfg M N (initList N (xs.map e))) := by
  have h₁ := first_run M N e d xs []
  have h₂ := second_run M N e d (xs.map e).reverse []
  simp only [List.append_nil] at h₁
  simp only [List.length_reverse, List.length_map, List.reverse_reverse, List.append_nil] at h₂
  have h := append_run (machine M N e (some d)).step h₁ h₂
  rw [left_halt]
  simpa only [show xs.length + 1 + (xs.length + 1) = 2 * xs.length + 2 by omega] using! h

/-- Without a letter, one step leads from the halting configuration of `M` with empty
output to the initial configuration of `N` on the empty word. -/
theorem transfer_run_none :
    (machine M N e none).step (leftCfg M N (haltList M [])) =
      some (rightCfg M N (initList N [])) := by
  rw [rightCfg_initList, left_halt]
  simp [FinTM2.step, machine, code, firstCfg, TM2.step, TM2.stepAux]

/-- The initial configuration of the composition is the embedding of that of `M`. -/
theorem initial_eq (d : Option (N.Γ N.k₀)) (xs : List (M.Γ M.k₀)) :
    initList (machine M N e d) xs = leftCfg M N (initList M xs) := by
  apply cfg_ext
  · rfl
  · rfl
  funext k
  cases k with
  | inl k =>
      by_cases hk : k = M.k₀
      · subst k; simp [initList, machine, leftCfg, joinedStacks]
      · simp [initList, machine, leftCfg, joinedStacks, hk]
  | inr k => cases k <;> simp [initList, machine, leftCfg, joinedStacks]

/-- The embedding of a halting configuration of `N` is the halting configuration of the
composition with the same output. -/
theorem terminal_eq (d : Option (N.Γ N.k₀)) (ys : List (N.Γ N.k₁)) :
    rightCfg M N (haltList N ys) = haltList (machine M N e d) ys := by
  apply cfg_ext
  · rfl
  · rfl
  funext k
  cases k with
  | inl k => simp [haltList, machine, rightCfg, joinedStacks]
  | inr k =>
      cases k with
      | inl k =>
          by_cases hk : k = N.k₁
          · subst k; simp [haltList, machine, rightCfg, joinedStacks]
          · simp [haltList, machine, rightCfg, joinedStacks, hk]
      | inr k => simp [haltList, machine, rightCfg, joinedStacks]

/-- From the halting configuration of `M` with output `xs`, the composition reaches the
initial configuration of `N` on the translation of `xs` within `2 * |xs| + 2` steps. If no
letter is at hand, the output alphabet of `M` is required to be empty. -/
theorem transfer_run (d : Option (N.Γ N.k₀)) (hd : d = none → IsEmpty (M.Γ M.k₁))
    (xs : List (M.Γ M.k₁)) :
    ∃ t ≤ 2 * xs.length + 2,
      (fun c : Option (Cfg M N) => c.bind (machine M N e d).step)^[t]
        (some (leftCfg M N (haltList M xs))) =
        some (rightCfg M N (initList N (xs.map e))) := by
  cases d with
  | none =>
      cases xs with
      | nil => exact ⟨1, by omega, transfer_run_none M N e⟩
      | cons x xs => exact ((hd rfl).false x).elim
  | some d => exact ⟨_, le_rfl, transfer_run_some M N e d xs⟩

/-- There is a letter of the input alphabet of `N` at hand, unless the output alphabet of `M`
is empty. -/
theorem exists_default (e : M.Γ M.k₁ → N.Γ N.k₀) :
    ∃ d : Option (N.Γ N.k₀), d = none → IsEmpty (M.Γ M.k₁) := by
  rcases isEmpty_or_nonempty (N.Γ N.k₀) with h | ⟨⟨d⟩⟩
  · exact ⟨none, fun _ => ⟨fun x => h.false (e x)⟩⟩
  · exact ⟨some d, fun h => by simp at h⟩

end Sequential

set_option backward.isDefEq.respectTransparency false in
open Sequential in
/-- Functions computable in polynomial time by Turing machines are closed under composition,
for arbitrary alphabets and encodings of the input, the intermediate value and the output. -/
theorem computableInPolyTime_comp {α β γ αΓ βΓ γΓ : Type} {eα : α → List αΓ} {eβ : β → List βΓ}
    {eγ : γ → List γΓ} {f : α → β} {g : β → γ}
    (h₁ : TM2ComputableInPolyTime eα eβ f) (h₂ : TM2ComputableInPolyTime eβ eγ g) :
    Nonempty (TM2ComputableInPolyTime eα eγ (g ∘ f)) := by
  let e : h₁.tm.Γ h₁.tm.k₁ → h₂.tm.Γ h₂.tm.k₀ :=
    fun x => h₂.inputAlphabet.symm (h₁.outputAlphabet x)
  obtain ⟨d, hd⟩ := exists_default h₁.tm h₂.tm e
  let q : Polynomial ℕ := X + C (factor h₁.tm) * h₁.time
  let p : Polynomial ℕ := h₁.time + 2 * q + 2 + h₂.time.comp q
  let T := machine h₁.tm h₂.tm e d
  suffices H : ∀ a, Nonempty (TM2OutputsInTime T ((eα a).map h₁.inputAlphabet.invFun)
      (some ((eγ ((g ∘ f) a)).map h₂.outputAlphabet.invFun)) (p.eval (eα a).length)) from
    ⟨{ tm := T
       inputAlphabet := h₁.inputAlphabet
       outputAlphabet := h₂.outputAlphabet
       time := p
       outputsFun := fun a => (H a).some }⟩
  intro a
  let r₁ := h₁.outputsFun a
  let r₂ := h₂.outputsFun (f a)
  have hl : (eβ (f a)).length ≤ q.eval (eα a).length := by
    have h := output_length h₁.tm r₁
    simpa [q] using h
  have ht₂ : h₂.time.eval (eβ (f a)).length ≤ h₂.time.eval (q.eval (eα a).length) :=
    Lax434930Proofs.PolynomialComposition.eval_mono h₂.time hl
  have hfirst := lift_run h₁.tm.step T.step (leftCfg h₁.tm h₂.tm)
    (fun _ _ h => left_step h₁.tm h₂.tm e d h) r₁.steps r₁.evals_in_steps
  obtain ⟨t, ht, hcopy⟩ := transfer_run h₁.tm h₂.tm e d hd
    ((eβ (f a)).map h₁.outputAlphabet.invFun)
  have hmiddle : ((eβ (f a)).map h₁.outputAlphabet.invFun).map e =
      (eβ (f a)).map h₂.inputAlphabet.invFun := by
    simp [e, List.map_map, Function.comp_def]
  rw [hmiddle] at hcopy
  have hsecond := lift_run h₂.tm.step T.step (rightCfg h₁.tm h₂.tm)
    (fun _ _ h => right_step h₁.tm h₂.tm e d h) r₂.steps r₂.evals_in_steps
  have hfull := append_run T.step (append_run T.step hfirst hcopy) hsecond
  refine ⟨⟨⟨r₁.steps + t + r₂.steps, ?_⟩, ?_⟩⟩
  · simpa only [initial_eq, terminal_eq h₁.tm h₂.tm e d, Function.comp_apply, T,
      Option.map_some] using! hfull
  · have hb₁ := r₁.steps_le_m
    have hb₂ := r₂.steps_le_m
    change r₁.steps ≤ h₁.time.eval (eα a).length at hb₁
    change r₂.steps ≤ h₂.time.eval (eβ (f a)).length at hb₂
    rw [List.length_map] at ht
    dsimp only [p]
    simp only [eval_add, eval_mul, eval_ofNat, eval_comp]
    omega

/-- A function that agrees everywhere with a function computable in polynomial time is
computable in polynomial time. -/
theorem polyTime_of_eq {Γ Δ : Type} {f g : List Γ → List Δ} (hf : PolyTime f)
    (h : ∀ w, f w = g w) : PolyTime g := by
  obtain rfl : f = g := funext h
  exact hf

/-- The input alphabet of a function computable in polynomial time is finite. -/
theorem finite_of_polyTime {Γ Δ : Type} {f : List Γ → List Δ} (hf : PolyTime f) :
    Finite Γ := by
  obtain ⟨h⟩ := hf
  have := h.tm.Γk₀Fin
  exact Finite.of_equiv _ h.inputAlphabet

/-- The composition of two functions computable in polynomial time is computable in
polynomial time, whatever the intermediate alphabet. -/
theorem polyTime_comp {Γ Δ Ω : Type} {f : List Γ → List Δ} {g : List Δ → List Ω}
    (hf : PolyTime f) (hg : PolyTime g) : PolyTime (g ∘ f) := by
  obtain ⟨hf⟩ := hf
  obtain ⟨hg⟩ := hg
  exact computableInPolyTime_comp hf hg

/-- The identity on words over a finite alphabet is computable in polynomial time. -/
theorem polyTime_id {Γ : Type} [Fintype Γ] : PolyTime (id : List Γ → List Γ) :=
  ⟨idComputableInPolyTime id⟩

/-- The output of a function computable in polynomial time has length bounded by a
polynomial in the length of the input. -/
theorem polyTime_length_le {Γ Δ : Type} {f : List Γ → List Δ} (hf : PolyTime f) :
    ∃ p : Polynomial ℕ, ∀ w : List Γ, (f w).length ≤ p.eval w.length := by
  obtain ⟨h⟩ := hf
  refine ⟨X + C (factor h.tm) * h.time, fun w => ?_⟩
  simpa using output_length h.tm (h.outputsFun w)

/-- Every set of words over a finite alphabet reduces to itself in polynomial time. -/
theorem reduces_refl {Γ : Type} [Fintype Γ] (A : Set (List Γ)) : Reduces A A :=
  ⟨id, polyTime_id, fun _ => Iff.rfl⟩

/-- Polynomial-time reducibility is transitive. -/
theorem reduces_trans {Γ Δ Ω : Type} {A : Set (List Γ)} {B : Set (List Δ)}
    {C : Set (List Ω)} (h₁ : Reduces A B) (h₂ : Reduces B C) : Reduces A C := by
  obtain ⟨f, hf, hAB⟩ := h₁
  obtain ⟨g, hg, hBC⟩ := h₂
  exact ⟨g ∘ f, polyTime_comp hf hg, fun w => (hAB w).trans (hBC (f w))⟩

/-- If a language is hard for a class and reduces in polynomial time to a set of words, then
that set is hard for the class as well. -/
theorem hard_of_reduces {C : Set Language} {A : Language} {Γ : Type} {B : Set (List Γ)}
    (hA : Hard C A) (h : Reduces A B) : Hard C B :=
  fun L hL => reduces_trans (hA L hL) h

/-- If a language is complete for a class and reduces in polynomial time to a set of words,
then that set is hard for the class. -/
theorem hard_of_complete_of_reduces {C : Set Language} {A : Language} {Γ : Type}
    {B : Set (List Γ)} (hA : Complete C A) (h : Reduces A B) : Hard C B :=
  hard_of_reduces hA.2 h

namespace Transducer

/- The stack alphabets below are a family defined by cases; `simp` rewrites `Function.update`
on such a family only with this option. -/
set_option backward.isDefEq.respectTransparency false

open Lax434930Proofs.InclusionAux.TimeCompiler.StackProgram

variable {Γ Δ σ : Type}

/-- The alphabets of a two-stack program: stack `false` holds the input, over `Γ`, and stack
`true` the output, over `Δ`. -/
def Alphabet (Γ Δ : Type) : Bool → Type
  | false => Γ
  | true => Δ

/-- The contents of the two stacks: the input stack and the output stack. -/
def twoStacks (xs : List Γ) (ys : List Δ) : (k : Bool) → List (Alphabet Γ Δ k)
  | false => xs
  | true => ys

/-- Replacing the input stack. -/
theorem update_input (xs xs' : List Γ) (ys : List Δ) :
    Function.update (twoStacks xs ys) false xs' = twoStacks xs' ys := by
  funext k
  cases k <;> simp [twoStacks]

/-- Replacing the output stack. -/
theorem update_output (xs : List Γ) (ys ys' : List Δ) :
    Function.update (twoStacks xs ys) true ys' = twoStacks xs ys' := by
  funext k
  cases k <;> simp [twoStacks]

/-- The input stack of a pair of stacks. -/
@[simp] theorem twoStacks_false (xs : List Γ) (ys : List Δ) : twoStacks xs ys false = xs :=
  rfl

/-- The output stack of a pair of stacks. -/
@[simp] theorem twoStacks_true (xs : List Γ) (ys : List Δ) : twoStacks xs ys true = ys :=
  rfl

/-- The store holding the word `xs` on the input stack and nothing on the output stack. -/
theorem ioStore_input (s : σ) (xs : List Γ) :
    ioStore (Γ := Alphabet Γ Δ) false s xs = ⟨s, twoStacks xs []⟩ := by
  apply Store.ext
  · rfl
  · funext k
    cases k <;> rfl

/-- The store holding the word `ys` on the output stack and nothing on the input stack. -/
theorem ioStore_output (s : σ) (ys : List Δ) :
    ioStore (Γ := Alphabet Γ Δ) true s ys = ⟨s, twoStacks [] ys⟩ := by
  apply Store.ext
  · rfl
  · funext k
    cases k <;> rfl

/-- Pop the input stack and remember whether a letter was there. -/
def drop : Program (Alphabet Γ Δ) Bool :=
  .atom (.pop false (fun _ b => b.isSome))

/-- Empty the input stack. -/
def clear : Program (Alphabet Γ Δ) Bool :=
  .seq drop (.loop (fun s => s) drop)

/-- Push the word `c` on the output stack, so that its first letter ends on top. -/
def emit : List Δ → Program (Alphabet Γ Δ) Bool
  | [] => .atom (.load id)
  | c :: cs => .seq (emit cs) (.atom (.push true (fun _ => c)))

/-- `drop` removes the top letter of the input stack, if any, and records whether there was
one. -/
theorem drop_executes (s : Bool) (xs : List Γ) (ys : List Δ) :
    Executes (drop (Γ := Γ) (Δ := Δ)) ⟨s, twoStacks xs ys⟩
      ⟨xs.head?.isSome, twoStacks xs.tail ys⟩ 1 := by
  have h := Executes.atom (.pop false (fun _ b => b.isSome))
    (⟨s, twoStacks xs ys⟩ : Store (Alphabet Γ Δ) Bool)
  simpa only [Op.apply, update_input, twoStacks_false] using! h

/-- After a first `drop` on the input stack `xs`, the loop of `clear` empties the input stack
in `2 * |xs| + 1` steps. -/
theorem clear_loop_executes (xs : List Γ) (ys : List Δ) :
    Executes (.loop (fun s => s) (drop (Γ := Γ) (Δ := Δ)))
      ⟨xs.head?.isSome, twoStacks xs.tail ys⟩ ⟨false, twoStacks [] ys⟩ (2 * xs.length + 1) := by
  induction xs with
  | nil => exact Executes.loop_false rfl
  | cons x xs ih =>
      have h := Executes.loop_true (b := fun s : Bool => s) rfl
        (drop_executes true xs ys) ih
      have hc : 1 + (2 * xs.length + 1) + 1 = 2 * (xs.length + 1) + 1 := by omega
      simpa only [List.head?_cons, List.tail_cons, Option.isSome_some, List.length_cons, hc]
        using h

/-- `clear` empties the input stack `xs` in `2 * |xs| + 2` steps and keeps the output
stack. -/
theorem clear_executes (s : Bool) (xs : List Γ) (ys : List Δ) :
    Executes (clear (Γ := Γ) (Δ := Δ)) ⟨s, twoStacks xs ys⟩ ⟨false, twoStacks [] ys⟩
      (2 * xs.length + 2) := by
  have h := Executes.seq (drop_executes s xs ys) (clear_loop_executes xs ys)
  have hc : 1 + (2 * xs.length + 1) = 2 * xs.length + 2 := by omega
  simpa only [hc] using! h

/-- `emit c` puts the word `c` on top of the output stack in `|c| + 1` steps. -/
theorem emit_executes (c : List Δ) (s : Bool) (xs : List Γ) (ys : List Δ) :
    Executes (emit (Γ := Γ) c) ⟨s, twoStacks xs ys⟩ ⟨s, twoStacks xs (c ++ ys)⟩ (c.length + 1) := by
  induction c with
  | nil => exact Executes.atom (.load id) _
  | cons c cs ih =>
      have h := Executes.atom (.push true (fun _ => c))
        (⟨s, twoStacks xs (cs ++ ys)⟩ : Store (Alphabet Γ Δ) Bool)
      simpa only [Op.apply, update_output, twoStacks_true] using! Executes.seq ih h

/-- Pop the input stack into the register. -/
def read : Program (Alphabet Γ Δ) (Option Γ) :=
  .atom (.pop false (fun _ b => b))

/-- Move the input stack to the output stack letter by letter, applying `h` to each letter.
The letter `d` only makes the pushed letter defined when the register is empty, which never
happens at a push. -/
def transfer (h : Γ → Δ) (d : Γ) : Program (Alphabet Γ Δ) (Option Γ) :=
  .seq read (.loop (fun s => s.isSome) (.seq (.atom (.push true (fun s => h (s.getD d)))) read))

/-- `read` removes the top letter of the input stack, if any, and stores it in the
register. -/
theorem read_executes (s : Option Γ) (xs : List Γ) (ys : List Δ) :
    Executes (read (Γ := Γ) (Δ := Δ)) ⟨s, twoStacks xs ys⟩ ⟨xs.head?, twoStacks xs.tail ys⟩ 1 := by
  have h := Executes.atom (.pop false (fun _ b => b))
    (⟨s, twoStacks xs ys⟩ : Store (Alphabet Γ Δ) (Option Γ))
  simpa only [Op.apply, update_input, twoStacks_false] using! h

/-- After a first `read` on the input stack `xs`, the loop of `transfer` puts the image of `xs`
under `h`, reversed, on top of the output stack in `3 * |xs| + 1` steps. -/
theorem transfer_loop_executes (h : Γ → Δ) (d : Γ) (xs : List Γ) (ys : List Δ) :
    Executes (.loop (fun s => s.isSome)
        (.seq (.atom (.push true (fun s => h (s.getD d)))) (read (Γ := Γ) (Δ := Δ))))
      ⟨xs.head?, twoStacks xs.tail ys⟩ ⟨none, twoStacks [] ((xs.map h).reverse ++ ys)⟩
      (3 * xs.length + 1) := by
  induction xs generalizing ys with
  | nil => exact Executes.loop_false rfl
  | cons x xs ih =>
      have hp := Executes.atom (.push true (fun s : Option Γ => h (s.getD d)))
        (⟨some x, twoStacks xs ys⟩ : Store (Alphabet Γ Δ) (Option Γ))
      simp only [Op.apply, update_output, twoStacks_true] at hp
      have hl := Executes.loop_true (b := fun s : Option Γ => s.isSome) rfl
        (Executes.seq hp (read_executes (some x) xs (h x :: ys))) (ih (h x :: ys))
      have hc : 1 + 1 + (3 * xs.length + 1) + 1 = 3 * (xs.length + 1) + 1 := by omega
      simpa only [List.head?_cons, List.tail_cons, List.map_cons, List.reverse_cons,
        List.append_assoc, List.singleton_append, List.length_cons, hc] using hl

/-- `transfer h d` empties the input stack `xs` and puts its image under `h`, reversed, on top
of the output stack, in `3 * |xs| + 2` steps. -/
theorem transfer_executes (h : Γ → Δ) (d : Γ) (s : Option Γ) (xs : List Γ) (ys : List Δ) :
    Executes (transfer h d) ⟨s, twoStacks xs ys⟩ ⟨none, twoStacks [] ((xs.map h).reverse ++ ys)⟩
      (3 * xs.length + 2) := by
  have hh := Executes.seq (read_executes s xs ys) (transfer_loop_executes h d xs ys)
  have hc : 1 + (3 * xs.length + 1) = 3 * xs.length + 2 := by omega
  simpa only [hc] using! hh

end Transducer

open Transducer Lax434930Proofs.InclusionAux.TimeCompiler.StackProgram in
/-- Every constant function on words over a finite alphabet is computable in polynomial
time. -/
theorem polyTime_const {Γ Δ : Type} [Fintype Γ] (c : List Δ) :
    PolyTime (fun _ : List Γ => c) := by
  have : Fintype (Alphabet Γ Δ false) := ‹Fintype Γ›
  apply program_polytime (Γ := Alphabet Γ Δ) (.seq clear (emit c)) false true false
    (id : List Γ → List Γ) (id : List Δ → List Δ) (fun _ => c) (C 2 * X + C (c.length + 3))
  intro w
  refine ⟨2 * w.length + 2 + (c.length + 1), ?_, ?_⟩
  · change _ ≤ (C 2 * X + C (c.length + 3) : Polynomial ℕ).eval w.length
    simp only [eval_add, eval_mul, eval_C, eval_X]
    omega
  · rw [ioStore_input, ioStore_output]
    simpa only [List.append_nil] using!
      Executes.seq (clear_executes false w []) (emit_executes c false [] [])

open Transducer Lax434930Proofs.InclusionAux.TimeCompiler.StackProgram in
/-- Applying a map defined on a finite alphabet to every letter of a word and reversing the
result is computable in polynomial time. -/
theorem polyTime_map_reverse {Γ Δ : Type} [Fintype Γ] (h : Γ → Δ) :
    PolyTime (fun w : List Γ => (w.map h).reverse) := by
  rcases isEmpty_or_nonempty Γ with hΓ | ⟨⟨d⟩⟩
  · refine polyTime_of_eq (polyTime_const (Γ := Γ) ([] : List Δ)) fun w => ?_
    cases w with
    | nil => rfl
    | cons x xs => exact (hΓ.false x).elim
  · have : Fintype (Alphabet Γ Δ false) := ‹Fintype Γ›
    apply program_polytime (Γ := Alphabet Γ Δ) (transfer h d) false true none
      (id : List Γ → List Γ) (id : List Δ → List Δ) (fun w => (w.map h).reverse)
      (C 3 * X + C 2)
    intro w
    refine ⟨3 * w.length + 2, ?_, ?_⟩
    · change _ ≤ (C 3 * X + C 2 : Polynomial ℕ).eval w.length
      simp only [eval_add, eval_mul, eval_C, eval_X]
      omega
    · rw [ioStore_input, ioStore_output]
      simpa only [List.append_nil] using! transfer_executes h d none w []

/-- Reversal of words over a finite alphabet is computable in polynomial time. -/
theorem polyTime_reverse {Γ : Type} [Fintype Γ] : PolyTime (List.reverse : List Γ → List Γ) :=
  polyTime_of_eq (polyTime_map_reverse (id : Γ → Γ)) fun w => by simp

/-- Applying a map defined on a finite alphabet to every letter of a word is computable in
polynomial time. -/
theorem polyTime_map {Γ Δ : Type} [Fintype Γ] (h : Γ → Δ) :
    PolyTime (List.map h) :=
  polyTime_of_eq (polyTime_comp polyTime_reverse (polyTime_map_reverse h)) fun w => by simp

end Lax238815Proofs.PolyTimeBasics
