import Lax238815Proofs.PolyTimeClosure.Transducer

/-!
# Running a machine on a part of the input

The letters of a word over a disjoint union `Γ ⊕ Ω` are of two kinds. If `f` is computable in
polynomial time on words over `Γ`, then so is the function that sends a word to `f` of the
word of its letters of the first kind, followed by the word of its letters of the second kind
(`polyTime_onLeft`). The closure properties of `Lax238815Proofs.PolyTimeClosure` that combine
two machines are derived from three facts: this one, closure under composition, and the
polynomial-time computability of sequential transducers.

The machine is a *sandwich* (`Sandwich.machine`): a structured stack program, the given
machine, and a second structured stack program, on the stacks of the given machine and some
extra stacks. The first program moves the letters of the first kind to the input stack of the
given machine and the letters of the second kind to a spare stack; the second program collects
the output of the machine and the spare stack on the output stack. The given machine never
touches the extra stacks.

The embedding of the given machine into the sandwich (joined stacks, lifted statements and
configurations, and the simulation of its steps) is adapted, with modifications, from
`Lax434930Proofs.TM2Composition` of lax-434930 (Apache-2.0).
-/

namespace Lax238815Proofs.PolyTimeClosure

open Turing Polynomial
open Lax238815.PolynomialTime Lax434930.PolynomialTime
open Lax238815Proofs.PolyTimeBasics
open Lax434930Proofs.TM2Bounds

/-- The letters of the first kind in a word over a disjoint union of two alphabets. -/
def lefts {Γ Ω : Type} (u : List (Γ ⊕ Ω)) : List Γ :=
  u.filterMap Sum.getLeft?

/-- The letters of the second kind in a word over a disjoint union of two alphabets. -/
def rights {Γ Ω : Type} (u : List (Γ ⊕ Ω)) : List Ω :=
  u.filterMap Sum.getRight?

section Letters

variable {Γ Ω Γ' Ω' : Type}

/-- The empty word has no letters of the first kind. -/
@[simp] theorem lefts_nil : lefts ([] : List (Γ ⊕ Ω)) = [] :=
  rfl

/-- The empty word has no letters of the second kind. -/
@[simp] theorem rights_nil : rights ([] : List (Γ ⊕ Ω)) = [] :=
  rfl

/-- A leading letter of the first kind is the first letter of the first kind. -/
@[simp] theorem lefts_cons_inl (x : Γ) (u : List (Γ ⊕ Ω)) :
    lefts (Sum.inl x :: u) = x :: lefts u :=
  rfl

/-- A leading letter of the second kind is not of the first kind. -/
@[simp] theorem lefts_cons_inr (e : Ω) (u : List (Γ ⊕ Ω)) : lefts (Sum.inr e :: u) = lefts u :=
  rfl

/-- A leading letter of the first kind is not of the second kind. -/
@[simp] theorem rights_cons_inl (x : Γ) (u : List (Γ ⊕ Ω)) :
    rights (Sum.inl x :: u) = rights u :=
  rfl

/-- A leading letter of the second kind is the first letter of the second kind. -/
@[simp] theorem rights_cons_inr (e : Ω) (u : List (Γ ⊕ Ω)) :
    rights (Sum.inr e :: u) = e :: rights u :=
  rfl

/-- The letters of the first kind of a concatenation. -/
@[simp] theorem lefts_append (u v : List (Γ ⊕ Ω)) : lefts (u ++ v) = lefts u ++ lefts v :=
  List.filterMap_append

/-- The letters of the second kind of a concatenation. -/
@[simp] theorem rights_append (u v : List (Γ ⊕ Ω)) : rights (u ++ v) = rights u ++ rights v :=
  List.filterMap_append

/-- A word of letters of the first kind consists of its letters of the first kind. -/
@[simp] theorem lefts_map_inl (w : List Γ) : lefts (w.map (Sum.inl : Γ → Γ ⊕ Ω)) = w := by
  induction w with
  | nil => rfl
  | cons x xs ih => simp [ih]

/-- A word of letters of the second kind has no letters of the first kind. -/
@[simp] theorem lefts_map_inr (w : List Ω) : lefts (w.map (Sum.inr : Ω → Γ ⊕ Ω)) = [] := by
  induction w with
  | nil => rfl
  | cons x xs ih => simp [ih]

/-- A word of letters of the first kind has no letters of the second kind. -/
@[simp] theorem rights_map_inl (w : List Γ) : rights (w.map (Sum.inl : Γ → Γ ⊕ Ω)) = [] := by
  induction w with
  | nil => rfl
  | cons x xs ih => simp [ih]

/-- A word of letters of the second kind consists of its letters of the second kind. -/
@[simp] theorem rights_map_inr (w : List Ω) : rights (w.map (Sum.inr : Ω → Γ ⊕ Ω)) = w := by
  induction w with
  | nil => rfl
  | cons x xs ih => simp [ih]

/-- Renaming the letters of each kind renames the letters of the first kind. -/
@[simp] theorem lefts_map_sumMap (a : Γ → Γ') (b : Ω → Ω') (u : List (Γ ⊕ Ω)) :
    lefts (u.map (Sum.map a b)) = (lefts u).map a := by
  induction u with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [ih]

/-- Renaming the letters of each kind renames the letters of the second kind. -/
@[simp] theorem rights_map_sumMap (a : Γ → Γ') (b : Ω → Ω') (u : List (Γ ⊕ Ω)) :
    rights (u.map (Sum.map a b)) = (rights u).map b := by
  induction u with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [ih]

/-- Exchanging the two kinds of letters exchanges the letters of the first kind with those of
the second. -/
@[simp] theorem lefts_map_swap (u : List (Γ ⊕ Ω)) : lefts (u.map Sum.swap) = rights u := by
  induction u with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [ih]

/-- Exchanging the two kinds of letters exchanges the letters of the second kind with those of
the first. -/
@[simp] theorem rights_map_swap (u : List (Γ ⊕ Ω)) : rights (u.map Sum.swap) = lefts u := by
  induction u with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [ih]

/-- A word has at most as many letters of the first kind as letters. -/
theorem length_lefts_le (u : List (Γ ⊕ Ω)) : (lefts u).length ≤ u.length :=
  List.length_filterMap_le _ _

/-- A word has at most as many letters of the second kind as letters. -/
theorem length_rights_le (u : List (Γ ⊕ Ω)) : (rights u).length ≤ u.length :=
  List.length_filterMap_le _ _

end Letters

namespace Sandwich

/- The stack alphabets below are families defined by cases; `simp` rewrites `Function.update`
on such families only with this option. -/
set_option backward.isDefEq.respectTransparency false

open Lax434930Proofs.TM2Composition (single single_same single_nil update_single)
open Lax434930Proofs.InclusionAux.TimeCompiler.StackProgram
open Lax238815Proofs.PolyTimeBasics.Sequential (initList_stk_eq_single haltList_stk_eq_single)

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin FinTM2.Γk₀Fin

variable (M : FinTM2) {J : Type} (Θ : J → Type) {R : Type}

/-- The stack alphabets of a sandwich: those of the machine `M` and those of the extra
stacks. -/
def Alphabet : M.K ⊕ J → Type
  | .inl k => M.Γ k
  | .inr j => Θ j

/-- The stacks of `M` and the extra stacks, put together. -/
def join (s : (k : M.K) → List (M.Γ k)) (e : (j : J) → List (Θ j)) :
    (k : M.K ⊕ J) → List (Alphabet M Θ k)
  | .inl k => s k
  | .inr j => e j

/-- A stack of `M` among the joined stacks. -/
@[simp] theorem join_inl (s : (k : M.K) → List (M.Γ k)) (e : (j : J) → List (Θ j)) (k : M.K) :
    join M Θ s e (.inl k) = s k :=
  rfl

/-- An extra stack among the joined stacks. -/
@[simp] theorem join_inr (s : (k : M.K) → List (M.Γ k)) (e : (j : J) → List (Θ j)) (j : J) :
    join M Θ s e (.inr j) = e j :=
  rfl

variable [DecidableEq J]

-- adapted from lax-434930 (Apache-2.0)
/-- Updating a stack of `M` in the joined stacks is updating it among the stacks of `M`. -/
theorem update_inl (s : (k : M.K) → List (M.Γ k)) (e : (j : J) → List (Θ j)) (k : M.K)
    (xs : List (M.Γ k)) :
    Function.update (join M Θ s e) (.inl k) xs = join M Θ (Function.update s k xs) e := by
  funext j
  cases j with
  | inl j => by_cases hj : j = k <;> simp_all [join]
  | inr j => simp [join]

-- adapted from lax-434930 (Apache-2.0)
/-- Updating an extra stack in the joined stacks is updating it among the extra stacks. -/
theorem update_inr (s : (k : M.K) → List (M.Γ k)) (e : (j : J) → List (Θ j)) (j : J)
    (xs : List (Θ j)) :
    Function.update (join M Θ s e) (.inr j) xs = join M Θ s (Function.update e j xs) := by
  funext i
  cases i with
  | inl i => simp [join]
  | inr i => by_cases hi : i = j <;> simp_all [join]

/-- Among the joined stacks, a single non-empty extra stack is a single non-empty stack. -/
theorem single_inr (j : J) (xs : List (Θ j)) :
    single (Alphabet M Θ) (.inr j) xs = join M Θ (fun _ => []) (single Θ j xs) := by
  have h : (fun _ => [] : (k : M.K ⊕ J) → List (Alphabet M Θ k)) =
      join M Θ (fun _ => []) (fun _ => []) := by
    funext i
    cases i <;> rfl
  rw [single, h, update_inr]
  rfl

variable (pre post : Program (Alphabet M Θ) (M.σ × R))

/-- The labels of a sandwich: those of the first program, of `M` and of the second program. -/
abbrev Label := Labels pre ⊕ (M.Λ ⊕ Labels post)

/-- The statements of a sandwich. -/
abbrev Stmt := TM2.Stmt (Alphabet M Θ) (Label M Θ pre post) (M.σ × R)

/-- The configurations of a sandwich. -/
abbrev Cfg := TM2.Cfg (Alphabet M Θ) (Label M Θ pre post) (M.σ × R)

-- adapted from lax-434930 (Apache-2.0)
/-- A statement of `M` as a statement of the sandwich; halting becomes a jump to the second
program. -/
def liftStmt : M.Stmt → Stmt M Θ pre post
  | .push k f q => .push (.inl k) (fun v => f v.1) (liftStmt q)
  | .pop k f q => .pop (.inl k) (fun v b => (f v.1 b, v.2)) (liftStmt q)
  | .peek k f q => .peek (.inl k) (fun v b => (f v.1 b, v.2)) (liftStmt q)
  | .load f q => .load (fun v => (f v.1, v.2)) (liftStmt q)
  | .branch f p q => .branch (fun v => f v.1) (liftStmt p) (liftStmt q)
  | .goto f => .goto (fun v => .inr (.inl (f v.1)))
  | .halt => .goto (fun _ => .inr (.inr (entry post)))

/-- The program of a sandwich: the first program, then `M`, then the second program. -/
def code : Label M Θ pre post → Stmt M Θ pre post
  | .inl l => compile pre Sum.inl (some (.inr (.inl M.main))) l
  | .inr (.inl l) => liftStmt M Θ pre post (M.m l)
  | .inr (.inr l) => compile post (fun l => .inr (.inr l)) none l

/-- The sandwich of the machine `M` between two structured programs on the stacks of `M` and
the extra stacks `J`, with input and output on extra stacks. -/
def machine [Fintype J] [Fintype R] (input output : J) [Fintype (Θ input)] (r₀ : R) :
    FinTM2 where
  K := M.K ⊕ J
  k₀ := .inr input
  k₁ := .inr output
  Γ := Alphabet M Θ
  Γk₀Fin := ‹Fintype (Θ input)›
  Λ := Label M Θ pre post
  main := .inl (entry pre)
  σ := M.σ × R
  initialState := (M.initialState, r₀)
  m := code M Θ pre post

-- adapted from lax-434930 (Apache-2.0)
/-- A configuration of `M` as a configuration of the sandwich, with a register value and the
contents of the extra stacks. -/
def liftCfg (r : R) (e : (j : J) → List (Θ j)) (c : M.Cfg) : Cfg M Θ pre post where
  l := some (c.l.elim (.inr (.inr (entry post))) (fun l => .inr (.inl l)))
  var := (c.var, r)
  stk := join M Θ c.stk e

-- adapted from lax-434930 (Apache-2.0)
/-- Executing a translated statement of `M` gives the embedding of the result of the original
statement, whatever the register and the extra stacks hold. -/
theorem lift_stepAux (r : R) (e : (j : J) → List (Θ j)) (q : M.Stmt) (v : M.σ)
    (s : (k : M.K) → List (M.Γ k)) :
    TM2.stepAux (liftStmt M Θ pre post q) (v, r) (join M Θ s e) =
      liftCfg M Θ pre post r e (TM2.stepAux q v s) := by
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
/-- The sandwich simulates every step of `M` on embedded configurations of `M`. -/
theorem lift_step [Fintype J] [Fintype R] (input output : J) [Fintype (Θ input)] (r₀ r : R)
    (e : (j : J) → List (Θ j)) {c c' : M.Cfg} (h : M.step c = some c') :
    (machine M Θ pre post input output r₀).step (liftCfg M Θ pre post r e c) =
      some (liftCfg M Θ pre post r e c') := by
  cases c with
  | mk l v s =>
      cases l with
      | none => simp [FinTM2.step, TM2.step] at h
      | some l =>
          have hd : TM2.stepAux (M.m l) v s = c' := Option.some.inj h
          rw [← hd]
          exact congrArg some (lift_stepAux M Θ pre post r e (M.m l) v s)

/-- A sandwich computes what its three parts compute one after another. If the first program
turns the input `u` into an input `xs` of `M` and some contents of the extra stacks, `M`
outputs `ys` on `xs` within `t` steps, and the second program turns `ys` and the extra stacks
into the output `v`, then the sandwich outputs `v` on `u` within the sum of the three
times. -/
theorem outputs [Fintype J] [Fintype R] (input output : J) [Fintype (Θ input)] (r₀ r₁ : R)
    {u : List (Θ input)} {v : List (Θ output)} {xs : List (M.Γ M.k₀)} {ys : List (M.Γ M.k₁)}
    {e : (j : J) → List (Θ j)} {a b t : ℕ}
    (hpre : Executes pre ⟨(M.initialState, r₀), join M Θ (fun _ => []) (single Θ input u)⟩
      ⟨(M.initialState, r₁), join M Θ (single M.Γ M.k₀ xs) e⟩ a)
    (hM : TM2OutputsInTime M xs (some ys) t)
    (hpost : Executes post ⟨(M.initialState, r₁), join M Θ (single M.Γ M.k₁ ys) e⟩
      ⟨(M.initialState, r₀), join M Θ (fun _ => []) (single Θ output v)⟩ b) :
    Nonempty (TM2OutputsInTime (machine M Θ pre post input output r₀) u (some v)
      (a + t + b)) := by
  let T := machine M Θ pre post input output r₀
  have h₁ : Runs (code M Θ pre post) (some (.inl (entry pre))) _ (some (.inr (.inl M.main))) _ a :=
    compile_correct hpre (code M Θ pre post) Sum.inl (some (.inr (.inl M.main))) (fun _ => rfl)
  have h₂ := lift_run M.step T.step (liftCfg M Θ pre post r₁ e)
    (fun _ _ h => lift_step M Θ pre post input output r₀ r₁ e h) hM.steps hM.evals_in_steps
  have h₃ : Runs (code M Θ pre post) (some (.inr (.inr (entry post)))) _ none _ b :=
    compile_correct hpost (code M Θ pre post) (fun l => .inr (.inr l)) none (fun _ => rfl)
  have e₀ : initList T u = config (some (.inl (entry pre)))
      ⟨(M.initialState, r₀), join M Θ (fun _ => []) (single Θ input u)⟩ := by
    apply cfg_ext
    · rfl
    · rfl
    · exact (initList_stk_eq_single T u).trans (single_inr M Θ input u)
  have e₁ : config (some (.inr (.inl M.main)))
      ⟨(M.initialState, r₁), join M Θ (single M.Γ M.k₀ xs) e⟩ =
      liftCfg M Θ pre post r₁ e (initList M xs) := by
    rw [liftCfg, initList_stk_eq_single]
    rfl
  have e₂ : liftCfg M Θ pre post r₁ e (haltList M ys) =
      config (some (.inr (.inr (entry post))))
        ⟨(M.initialState, r₁), join M Θ (single M.Γ M.k₁ ys) e⟩ := by
    rw [liftCfg, haltList_stk_eq_single]
    rfl
  have e₃ : haltList T v = config none
      ⟨(M.initialState, r₀), join M Θ (fun _ => []) (single Θ output v)⟩ := by
    apply cfg_ext
    · rfl
    · rfl
    · exact (haltList_stk_eq_single T v).trans (single_inr M Θ output v)
  unfold Runs at h₁ h₃
  rw [e₁] at h₁
  rw [← e₂] at h₃
  have hfull := append_run T.step (append_run T.step h₁ h₂) h₃
  refine ⟨⟨⟨a + hM.steps + b, ?_⟩, ?_⟩⟩
  · rw [← e₀, ← e₃] at hfull
    exact hfull
  · have hb := hM.steps_le_m
    change a + hM.steps + b ≤ a + t + b
    omega

end Sandwich

namespace Framing

/- The stack alphabets below are families defined by cases; `simp` rewrites `Function.update`
on such families only with this option. -/
set_option backward.isDefEq.respectTransparency false

open Lax434930Proofs.TM2Composition (single single_same single_nil update_single)
open Lax434930Proofs.InclusionAux.TimeCompiler.StackProgram
open Sandwich

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin FinTM2.Γk₀Fin

/-- The extra stacks of the frame machine: the input, the kept letters, and the output. -/
inductive Slot
  | inp
  | save
  | out
  deriving DecidableEq, Fintype

variable (M : FinTM2) (Γ Ω Δ : Type)

/-- The alphabets of the extra stacks: the input holds letters of both kinds, the spare stack
the kept letters, the output results and kept letters. -/
def SlotAlphabet : Slot → Type
  | .inp => Γ ⊕ Ω
  | .save => Ω
  | .out => Δ ⊕ Ω

/-- The register of the frame machine: a letter read from the input, and a letter on its way
to the output. -/
abbrev Reg := Option (Γ ⊕ Ω) × Option (Δ ⊕ Ω)

/-- The programs of the frame machine. -/
abbrev Prog := Program (Alphabet M (SlotAlphabet Γ Ω Δ)) (M.σ × Reg Γ Ω Δ)

/-- The stores of the frame machine. -/
abbrev St := Store (Alphabet M (SlotAlphabet Γ Ω Δ)) (M.σ × Reg Γ Ω Δ)

variable {Γ Ω Δ}

/-- The contents of the three extra stacks. -/
def slots (i : List (Γ ⊕ Ω)) (s : List Ω) (o : List (Δ ⊕ Ω)) :
    (j : Slot) → List (SlotAlphabet Γ Ω Δ j)
  | .inp => i
  | .save => s
  | .out => o

/-- The stacks of `M` together with the three extra stacks. -/
def layout (st : (k : M.K) → List (M.Γ k)) (i : List (Γ ⊕ Ω)) (s : List Ω)
    (o : List (Δ ⊕ Ω)) : (k : M.K ⊕ Slot) → List (Alphabet M (SlotAlphabet Γ Ω Δ) k) :=
  join M (SlotAlphabet Γ Ω Δ) st (slots i s o)

variable (st : (k : M.K) → List (M.Γ k)) (i : List (Γ ⊕ Ω)) (s : List Ω) (o : List (Δ ⊕ Ω))

/-- A stack of `M` among all stacks. -/
@[simp] theorem layout_inl (k : M.K) : layout M st i s o (.inl k) = st k :=
  rfl

/-- The input stack among all stacks. -/
@[simp] theorem layout_inp : layout M st i s o (.inr .inp) = i :=
  rfl

/-- The spare stack among all stacks. -/
@[simp] theorem layout_save : layout M st i s o (.inr .save) = s :=
  rfl

/-- The output stack among all stacks. -/
@[simp] theorem layout_out : layout M st i s o (.inr .out) = o :=
  rfl

/-- Replacing a stack of `M`. -/
theorem update_layout_inl (k : M.K) (xs : List (M.Γ k)) :
    Function.update (layout M st i s o) (.inl k) xs =
      layout M (Function.update st k xs) i s o :=
  update_inl M _ st _ k xs

/-- Replacing the input stack. -/
theorem update_layout_inp (i' : List (Γ ⊕ Ω)) :
    Function.update (layout M st i s o) (.inr .inp) i' = layout M st i' s o := by
  funext j
  rcases j with j | _ | _ | _ <;> simp [layout, join, slots]

/-- Replacing the spare stack. -/
theorem update_layout_save (s' : List Ω) :
    Function.update (layout M st i s o) (.inr .save) s' = layout M st i s' o := by
  funext j
  rcases j with j | _ | _ | _ <;> simp [layout, join, slots]

/-- Replacing the output stack. -/
theorem update_layout_out (o' : List (Δ ⊕ Ω)) :
    Function.update (layout M st i s o) (.inr .out) o' = layout M st i s o' := by
  funext j
  rcases j with j | _ | _ | _ <;> simp [layout, join, slots]

/-- Only the input stack non-empty, as contents of the three extra stacks. -/
theorem single_inp (u : List (Γ ⊕ Ω)) :
    single (SlotAlphabet Γ Ω Δ) .inp u = slots u [] [] := by
  funext j
  cases j <;> simp [single, slots]

/-- Only the output stack non-empty, as contents of the three extra stacks. -/
theorem single_out (v : List (Δ ⊕ Ω)) :
    single (SlotAlphabet Γ Ω Δ) .out v = slots ([] : List (Γ ⊕ Ω)) [] v := by
  funext j
  cases j <;> simp [single, slots]

variable (Γ Ω Δ)

/-- Pop the input stack into the first register. -/
def readInp : Prog M Γ Ω Δ :=
  .atom (.pop (.inr .inp) (fun v b => (v.1, b, v.2.2)))

/-- The first program: move the letters of the first kind, translated by `toM`, to the input
stack of `M` and the letters of the second kind to the spare stack. The letters `dΓ` and `dΩ`
only make the pushed letters defined when the register holds no letter of the right kind,
which never happens at a push. -/
def split (toM : Γ → M.Γ M.k₀) (dΓ : Γ) (dΩ : Ω) : Prog M Γ Ω Δ :=
  .seq (readInp M Γ Ω Δ) (.loop (fun v => v.2.1.isSome)
    (.seq (.branch (fun v => v.2.1.elim false Sum.isLeft)
        (.atom (.push (.inl M.k₀) (fun v => toM ((v.2.1.bind Sum.getLeft?).getD dΓ))))
        (.atom (.push (.inr .save) (fun v => (v.2.1.bind Sum.getRight?).getD dΩ))))
      (readInp M Γ Ω Δ)))

/-- Pop the spare stack into the second register. -/
def readSave : Prog M Γ Ω Δ :=
  .atom (.pop (.inr .save) (fun v b => (v.1, v.2.1, b.map Sum.inr)))

/-- Pop the output stack of `M` into the second register, translating the letter by
`fromM`. -/
def readResult (fromM : M.Γ M.k₁ → Δ) : Prog M Γ Ω Δ :=
  .atom (.pop (.inl M.k₁) (fun v b => (v.1, v.2.1, b.map (fun y => Sum.inl (fromM y)))))

/-- Push the second register on the output stack. The letter `dΩ` only makes the pushed
letter defined when the register is empty, which never happens at a push. -/
def writeOut (dΩ : Ω) : Prog M Γ Ω Δ :=
  .atom (.push (.inr .out) (fun v => v.2.2.getD (Sum.inr dΩ)))

/-- The second program: move the spare stack and then the output of `M`, translated by
`fromM`, to the output stack. -/
def merge (fromM : M.Γ M.k₁ → Δ) (dΩ : Ω) : Prog M Γ Ω Δ :=
  .seq (readSave M Γ Ω Δ) (.seq
    (.loop (fun v => v.2.2.isSome) (.seq (writeOut M Γ Ω Δ dΩ) (readSave M Γ Ω Δ)))
    (.seq (readResult M Γ Ω Δ fromM)
      (.loop (fun v => v.2.2.isSome) (.seq (writeOut M Γ Ω Δ dΩ) (readResult M Γ Ω Δ fromM)))))

variable {Γ Ω Δ}

/-- `readInp` removes the top letter of the input stack, if any, and stores it in the first
register. -/
theorem readInp_executes (v : M.σ × Reg Γ Ω Δ) :
    Executes (readInp M Γ Ω Δ) ⟨v, layout M st i s o⟩
      ⟨(v.1, i.head?, v.2.2), layout M st i.tail s o⟩ 1 := by
  have h : Executes (readInp M Γ Ω Δ) (⟨v, layout M st i s o⟩ : St M Γ Ω Δ) _ 1 :=
    Executes.atom _ _
  simpa only [Op.apply, update_layout_inp, layout_inp] using! h

/-- After a first `readInp` on the input `u`, the loop of `split` puts the letters of the
first kind, translated and reversed, on top of the input stack of `M`, and the letters of the
second kind, reversed, on top of the spare stack, in `4 * |u| + 1` steps. -/
theorem split_loop_executes (toM : Γ → M.Γ M.k₀) (dΓ : Γ) (dΩ : Ω) (q : M.σ)
    (r : Option (Δ ⊕ Ω)) (u : List (Γ ⊕ Ω)) (xs : List (M.Γ M.k₀)) :
    Executes (.loop (fun v => v.2.1.isSome)
        (.seq (.branch (fun v => v.2.1.elim false Sum.isLeft)
            (.atom (.push (.inl M.k₀) (fun v => toM ((v.2.1.bind Sum.getLeft?).getD dΓ))))
            (.atom (.push (.inr .save) (fun v => (v.2.1.bind Sum.getRight?).getD dΩ))))
          (readInp M Γ Ω Δ)))
      ⟨(q, u.head?, r), layout M (single M.Γ M.k₀ xs) u.tail s o⟩
      ⟨(q, none, r), layout M (single M.Γ M.k₀ (((lefts u).map toM).reverse ++ xs)) []
        ((rights u).reverse ++ s) o⟩ (4 * u.length + 1) := by
  induction u generalizing xs s with
  | nil => exact Executes.loop_false rfl
  | cons z u ih =>
      have hc : 1 + 1 + 1 + (4 * u.length + 1) + 1 = 4 * (u.length + 1) + 1 := by omega
      cases z with
      | inl x =>
          have hp := Executes.atom
            (.push (.inl M.k₀) (fun v => toM ((v.2.1.bind Sum.getLeft?).getD dΓ)))
            (⟨(q, some (.inl x), r), layout M (single M.Γ M.k₀ xs) u s o⟩ : St M Γ Ω Δ)
          simp only [Op.apply, update_layout_inl, layout_inl, single_same, update_single,
            Option.bind_some, Sum.getLeft?_inl, Option.getD_some] at hp
          have hb := Executes.branch_true
            (q := .atom (.push (.inr .save) (fun v => (v.2.1.bind Sum.getRight?).getD dΩ)))
            (b := fun v : M.σ × Reg Γ Ω Δ => v.2.1.elim false Sum.isLeft) rfl hp
          have hl := Executes.loop_true (b := fun v : M.σ × Reg Γ Ω Δ => v.2.1.isSome) rfl
            (Executes.seq hb (readInp_executes M _ u s o (q, some (.inl x), r)))
            (ih s (toM x :: xs))
          simpa only [List.head?_cons, List.tail_cons, lefts_cons_inl, rights_cons_inl,
            List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
            List.length_cons, hc] using hl
      | inr e =>
          have hp := Executes.atom
            (.push (.inr .save) (fun v => (v.2.1.bind Sum.getRight?).getD dΩ))
            (⟨(q, some (.inr e), r), layout M (single M.Γ M.k₀ xs) u s o⟩ : St M Γ Ω Δ)
          simp only [Op.apply, update_layout_save, layout_save, Option.bind_some,
            Sum.getRight?_inr, Option.getD_some] at hp
          have hb := Executes.branch_false
            (p := .atom (.push (.inl M.k₀)
              (fun v => toM ((v.2.1.bind Sum.getLeft?).getD dΓ))))
            (b := fun v : M.σ × Reg Γ Ω Δ => v.2.1.elim false Sum.isLeft) rfl hp
          have hl := Executes.loop_true (b := fun v : M.σ × Reg Γ Ω Δ => v.2.1.isSome) rfl
            (Executes.seq hb (readInp_executes M _ u (e :: s) o (q, some (.inr e), r)))
            (ih (e :: s) xs)
          simpa only [List.head?_cons, List.tail_cons, lefts_cons_inr, rights_cons_inr,
            List.reverse_cons, List.append_assoc, List.singleton_append,
            List.length_cons, hc] using hl

/-- `split` empties the input `u`, puts its letters of the first kind, translated and
reversed, on the input stack of `M` and its letters of the second kind, reversed, on the
spare stack, in `4 * |u| + 2` steps. -/
theorem split_executes (toM : Γ → M.Γ M.k₀) (dΓ : Γ) (dΩ : Ω) (u : List (Γ ⊕ Ω)) :
    Executes (split M Γ Ω Δ toM dΓ dΩ)
      ⟨(M.initialState, none, none), layout M (fun _ => []) u [] []⟩
      ⟨(M.initialState, none, none),
        layout M (single M.Γ M.k₀ ((lefts u).map toM).reverse) [] (rights u).reverse []⟩
      (4 * u.length + 2) := by
  have h₁ := readInp_executes M (fun _ => []) u [] ([] : List (Δ ⊕ Ω))
    (M.initialState, none, none)
  have h₂ := split_loop_executes M [] ([] : List (Δ ⊕ Ω)) toM dΓ dΩ M.initialState none u []
  rw [single_nil] at h₂
  have hc : 1 + (4 * u.length + 1) = 4 * u.length + 2 := by omega
  simpa only [List.append_nil, hc] using! Executes.seq h₁ h₂

/-- `readSave` removes the top letter of the spare stack, if any, and stores it in the second
register. -/
theorem readSave_executes (v : M.σ × Reg Γ Ω Δ) :
    Executes (readSave M Γ Ω Δ) ⟨v, layout M st i s o⟩
      ⟨(v.1, v.2.1, s.head?.map Sum.inr), layout M st i s.tail o⟩ 1 := by
  have h : Executes (readSave M Γ Ω Δ) (⟨v, layout M st i s o⟩ : St M Γ Ω Δ) _ 1 :=
    Executes.atom _ _
  simpa only [Op.apply, update_layout_save, layout_save] using! h

/-- `readResult` removes the top letter of the output stack of `M`, if any, and stores its
translation in the second register. -/
theorem readResult_executes (fromM : M.Γ M.k₁ → Δ) (ys : List (M.Γ M.k₁))
    (v : M.σ × Reg Γ Ω Δ) :
    Executes (readResult M Γ Ω Δ fromM) ⟨v, layout M (single M.Γ M.k₁ ys) i s o⟩
      ⟨(v.1, v.2.1, ys.head?.map (fun y => Sum.inl (fromM y))),
        layout M (single M.Γ M.k₁ ys.tail) i s o⟩ 1 := by
  have h := Executes.atom
    (.pop (.inl M.k₁) (fun v b => (v.1, v.2.1, b.map (fun y => Sum.inl (fromM y)))))
    (⟨v, layout M (single M.Γ M.k₁ ys) i s o⟩ : St M Γ Ω Δ)
  simpa only [Op.apply, update_layout_inl, layout_inl, single_same, update_single] using! h

/-- `writeOut` puts the letter held in the second register on top of the output stack. -/
theorem writeOut_executes (dΩ : Ω) (q : M.σ) (r : Option (Γ ⊕ Ω)) (z : Δ ⊕ Ω) :
    Executes (writeOut M Γ Ω Δ dΩ) ⟨(q, r, some z), layout M st i s o⟩
      ⟨(q, r, some z), layout M st i s (z :: o)⟩ 1 := by
  have h := Executes.atom (.push (.inr .out) (fun v => v.2.2.getD (Sum.inr dΩ)))
    (⟨(q, r, some z), layout M st i s o⟩ : St M Γ Ω Δ)
  simpa only [Op.apply, update_layout_out, layout_out, Option.getD_some] using! h

/-- After a first `readSave` on the spare stack `sv`, the first loop of `merge` puts `sv`,
reversed, on top of the output stack in `3 * |sv| + 1` steps. -/
theorem save_loop_executes (dΩ : Ω) (q : M.σ) (r : Option (Γ ⊕ Ω)) (sv : List Ω) :
    Executes (.loop (fun v => v.2.2.isSome) (.seq (writeOut M Γ Ω Δ dΩ) (readSave M Γ Ω Δ)))
      ⟨(q, r, sv.head?.map Sum.inr), layout M st i sv.tail o⟩
      ⟨(q, r, none), layout M st i [] ((sv.map Sum.inr).reverse ++ o)⟩ (3 * sv.length + 1) := by
  induction sv generalizing o with
  | nil => exact Executes.loop_false rfl
  | cons e sv ih =>
      have hl := Executes.loop_true (b := fun v : M.σ × Reg Γ Ω Δ => v.2.2.isSome) rfl
        (Executes.seq (writeOut_executes M st i sv o dΩ q r (Sum.inr e))
          (readSave_executes M st i sv (Sum.inr e :: o) (q, r, some (Sum.inr e))))
        (ih (Sum.inr e :: o))
      have hc : 1 + 1 + (3 * sv.length + 1) + 1 = 3 * (sv.length + 1) + 1 := by omega
      simpa only [List.head?_cons, List.tail_cons, Option.map_some, List.map_cons,
        List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons, hc]
        using hl

/-- After a first `readResult` on the output `ys` of `M`, the second loop of `merge` puts the
translation of `ys`, reversed, on top of the output stack in `3 * |ys| + 1` steps. -/
theorem result_loop_executes (fromM : M.Γ M.k₁ → Δ) (dΩ : Ω) (q : M.σ) (r : Option (Γ ⊕ Ω))
    (ys : List (M.Γ M.k₁)) :
    Executes (.loop (fun v => v.2.2.isSome)
        (.seq (writeOut M Γ Ω Δ dΩ) (readResult M Γ Ω Δ fromM)))
      ⟨(q, r, ys.head?.map (fun y => Sum.inl (fromM y))),
        layout M (single M.Γ M.k₁ ys.tail) i s o⟩
      ⟨(q, r, none), layout M (single M.Γ M.k₁ []) i s
        ((ys.map (fun y => Sum.inl (fromM y))).reverse ++ o)⟩ (3 * ys.length + 1) := by
  induction ys generalizing o with
  | nil => exact Executes.loop_false rfl
  | cons y ys ih =>
      have hl := Executes.loop_true (b := fun v : M.σ × Reg Γ Ω Δ => v.2.2.isSome) rfl
        (Executes.seq (writeOut_executes M _ i s o dΩ q r (Sum.inl (fromM y)))
          (readResult_executes M i s (Sum.inl (fromM y) :: o) fromM ys
            (q, r, some (Sum.inl (fromM y)))))
        (ih (Sum.inl (fromM y) :: o))
      have hc : 1 + 1 + (3 * ys.length + 1) + 1 = 3 * (ys.length + 1) + 1 := by omega
      simpa only [List.head?_cons, List.tail_cons, Option.map_some, List.map_cons,
        List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons, hc]
        using hl

/-- `merge` empties the spare stack `sv` and the output stack `ys` of `M`, and leaves the
translation of `ys`, reversed, followed by `sv`, reversed, on the output stack, in
`3 * |sv| + 3 * |ys| + 4` steps. -/
theorem merge_executes (fromM : M.Γ M.k₁ → Δ) (dΩ : Ω) (sv : List Ω) (ys : List (M.Γ M.k₁)) :
    Executes (merge M Γ Ω Δ fromM dΩ)
      ⟨(M.initialState, none, none), layout M (single M.Γ M.k₁ ys) [] sv []⟩
      ⟨(M.initialState, none, none), layout M (fun _ => []) [] []
        ((ys.map (fun y => Sum.inl (fromM y))).reverse ++ (sv.map Sum.inr).reverse)⟩
      (3 * sv.length + 3 * ys.length + 4) := by
  have h₁ := readSave_executes M (single M.Γ M.k₁ ys) ([] : List (Γ ⊕ Ω)) sv
    ([] : List (Δ ⊕ Ω)) (M.initialState, none, none)
  have h₂ := save_loop_executes M (single M.Γ M.k₁ ys) ([] : List (Γ ⊕ Ω))
    ([] : List (Δ ⊕ Ω)) dΩ M.initialState none sv
  have h₃ := readResult_executes M ([] : List (Γ ⊕ Ω)) ([] : List Ω)
    ((sv.map Sum.inr).reverse ++ []) fromM ys (M.initialState, none, none)
  have h₄ := result_loop_executes M ([] : List (Γ ⊕ Ω)) ([] : List Ω)
    ((sv.map Sum.inr).reverse ++ []) fromM dΩ M.initialState none ys
  rw [single_nil] at h₄
  have hc : 1 + (3 * sv.length + 1 + (1 + (3 * ys.length + 1))) =
      3 * sv.length + 3 * ys.length + 4 := by omega
  simpa only [List.append_nil, hc] using!
    Executes.seq h₁ (Executes.seq h₂ (Executes.seq h₃ h₄))

end Framing

/- The input and output alphabets of the machine below are `Γ ⊕ Ω` and `Δ ⊕ Ω` only after
unfolding a family defined by cases; rewriting accepts this only with the option. -/
set_option backward.isDefEq.respectTransparency false in
open Framing Sandwich Lax434930Proofs.InclusionAux.TimeCompiler.StackProgram in
/-- The frame machine in its raw form. If `f` is computable in polynomial time and the
alphabets `Γ` and `Ω` have a letter each, then so is the function that applies `f` to the
reversed word of the letters of the first kind, writes the result reversed, and appends the
letters of the second kind. -/
theorem polyTime_onLeft_reverse {Γ Δ Ω : Type} [Fintype Γ] [Fintype Δ] [Fintype Ω] (dΓ : Γ)
    (dΩ : Ω) {f : List Γ → List Δ} (hf : PolyTime f) :
    PolyTime (fun u : List (Γ ⊕ Ω) =>
      ((f (lefts u).reverse).map Sum.inl).reverse ++ (rights u).map Sum.inr) := by
  obtain ⟨h⟩ := hf
  have : Fintype (SlotAlphabet Γ Ω Δ .inp) := inferInstanceAs (Fintype (Γ ⊕ Ω))
  let pre := split h.tm Γ Ω Δ h.inputAlphabet.invFun dΓ dΩ
  let post := merge h.tm Γ Ω Δ h.outputAlphabet dΩ
  let T := machine h.tm (SlotAlphabet Γ Ω Δ) pre post .inp .out (none, none)
  let p : Polynomial ℕ := C 10 * X + C 6 + h.time + C 3 * (C (factor h.tm) * h.time)
  suffices H : ∀ u : List (Γ ⊕ Ω), Nonempty (TM2OutputsInTime T (List.map id u)
      (some (List.map id
        (((f (lefts u).reverse).map Sum.inl).reverse ++ (rights u).map Sum.inr)))
      (p.eval u.length)) from
    ⟨{ tm := T
       inputAlphabet := Equiv.refl _
       outputAlphabet := Equiv.refl _
       time := p
       outputsFun := fun u => (H u).some }⟩
  intro u
  rw [List.map_id, List.map_id]
  let r := h.outputsFun (lefts u).reverse
  have hpre := split_executes h.tm (Δ := Δ) h.inputAlphabet.invFun dΓ dΩ u
  have hpost := merge_executes h.tm (Γ := Γ) h.outputAlphabet dΩ (rights u).reverse
    ((f (lefts u).reverse).map h.outputAlphabet.invFun)
  rw [← List.map_reverse] at hpre
  have hout : (((f (lefts u).reverse).map h.outputAlphabet.invFun).map
      (fun y => (Sum.inl (h.outputAlphabet y) : Δ ⊕ Ω))).reverse ++
      ((rights u).reverse.map Sum.inr).reverse =
      ((f (lefts u).reverse).map Sum.inl).reverse ++ (rights u).map Sum.inr := by
    simp [List.map_reverse, Function.comp_def]
  rw [hout] at hpost
  obtain ⟨res⟩ := outputs h.tm (SlotAlphabet Γ Ω Δ) pre post .inp .out (none, none)
    (none, none) (by rw [single_inp]; exact hpre) r (by rw [single_out]; exact hpost)
  refine ⟨⟨res.toEvalsTo, res.steps_le_m.trans ?_⟩⟩
  have hlen := output_length h.tm r
  have hl : (lefts u).reverse.length ≤ u.length := by
    rw [List.length_reverse]
    exact length_lefts_le u
  have hr := length_rights_le u
  have ht : h.time.eval (lefts u).reverse.length ≤ h.time.eval u.length :=
    Lax434930Proofs.PolynomialComposition.eval_mono h.time hl
  simp only [List.length_map, List.length_reverse, id] at hlen hl ht ⊢
  have hm := Nat.mul_le_mul_left (factor h.tm) ht
  simp only [p, eval_add, eval_mul, eval_C, eval_X]
  omega

end Lax238815Proofs.PolyTimeClosure
