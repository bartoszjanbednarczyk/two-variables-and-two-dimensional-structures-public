import Lax238815Proofs.PolyTimeIteration.LoopMachine

/-!
# Repeating a polynomial-time function while a test on the first letter holds

If `F` is computable in polynomial time on words over an alphabet `A`, then the function that
applies `F` once and then again and again, as long as the first letter of the current word
satisfies a test, is computable in polynomial time, provided the number of rounds and the
lengths of all intermediate words are polynomially bounded in the length of the input
(`polyTime_doWhile_reverse`). The input is a word over a possibly different alphabet, sent to
`A` letter by letter, so that the bounds are asked for the inputs only and not for all words
over `A`. Without the bound on the lengths the statement fails: repeated doubling takes
exponential time.

The machine is the loop machine of `Lax238815Proofs.PolyTimeIteration.LoopMachine` with two
extra stacks, for the input and for the output, and a register for a letter in transit and the
first letter of the current word. Words are moved between stacks by one structured program
(`Moving.move`); every move reverses the word, and two moves through the output stack bring
the output of the given machine back to its input stack.

The moving program generalises the transfer programs of `Lax238815Proofs.PolyTimeBasics` and
of `Lax238815Proofs.PolyTimeClosure.Framing`, which follow `StackTransfer` of
`Lax434930Proofs.InclusionAux.TimeCompiler` in lax-434930 (Apache-2.0).
-/

namespace Lax238815Proofs.PolyTimeIteration

open Turing Polynomial
open Lax238815.PolynomialTime Lax434930.PolynomialTime
open Lax238815Proofs.PolyTimeBasics Lax238815Proofs.PolyTimeClosure
open Lax434930Proofs.TM2Bounds

/-- The test whether a word has a first letter and this letter satisfies `cont`. -/
def headIs {A : Type} (cont : A → Bool) (x : List A) : Bool :=
  x.head?.elim false cont

/-- The empty word has no first letter. -/
@[simp] theorem headIs_nil {A : Type} (cont : A → Bool) : headIs cont [] = false :=
  rfl

/-- The test on a non-empty word is the test on its first letter. -/
@[simp] theorem headIs_cons {A : Type} (cont : A → Bool) (a : A) (x : List A) :
    headIs cont (a :: x) = cont a :=
  rfl

namespace Moving

open Lax434930Proofs.InclusionAux.TimeCompiler.StackProgram

variable {K : Type} [DecidableEq K] {Φ : K → Type} {S A : Type}

/-- The registers of a moving program: the control of another machine, which is kept, the
letter in transit, and the last letter moved. -/
abbrev Reg (S A : Type) := S × (Option A × Option A)

/-- Pop the stack `src` into the register for the letter in transit, translating the letter
by `e`; the letter that was in transit becomes the last letter moved. -/
def read (S : Type) (src : K) (e : Φ src → A) : Program Φ (Reg S A) :=
  .atom (.pop src (fun v b => (v.1, b.map e, v.2.1)))

/-- Push the letter in transit, translated by `g`, on the stack `dst`. The letter `d` only
makes the pushed letter defined when no letter is in transit, which never happens at a
push. -/
def write (S : Type) (dst : K) (g : A → Φ dst) (d : A) : Program Φ (Reg S A) :=
  .atom (.push dst (fun v => g (v.2.1.getD d)))

/-- Forget the letter in transit and the last letter moved. -/
def reset (Φ : K → Type) (S A : Type) : Program Φ (Reg S A) :=
  .atom (.load (fun v => (v.1, none, none)))

-- adapted from lax-434930 (Apache-2.0)
/-- Move the stack `src` to the stack `dst` letter by letter, translating the letters by `e`
and then by `g`, and remember the last letter moved. -/
def move (S : Type) (src dst : K) (e : Φ src → A) (g : A → Φ dst) (d : A) :
    Program Φ (Reg S A) :=
  .seq (reset Φ S A) (.seq (read S src e)
    (.loop (fun v => v.2.1.isSome) (.seq (write S dst g d) (read S src e))))

-- adapted from lax-434930 (Apache-2.0)
/-- After a first `read` on the stack `xs`, the loop of `move` puts the translation of `xs`,
reversed, on top of the stack `dst` in `3 * |xs| + 1` steps. If a letter was moved, the
register then remembers the last letter moved, translated by `e`: it is the letter whose image
under `g` is now on top of `dst`. If no letter was moved, the register remembers what it
remembered before. -/
theorem move_loop_executes (src dst : K) (hne : src ≠ dst) (e : Φ src → A) (g : A → Φ dst)
    (d : A) (q : S) (xs : List (Φ src)) (last : Option A) (st : (k : K) → List (Φ k)) :
    Executes (.loop (fun v => v.2.1.isSome) (.seq (write S dst g d) (read S src e)))
      ⟨(q, xs.head?.map e, last), Function.update st src xs.tail⟩
      ⟨(q, none, ((xs.map e).reverse ++ last.toList).head?),
        Function.update (Function.update st src [])
          dst ((xs.map (fun x => g (e x))).reverse ++ st dst)⟩
      (3 * xs.length + 1) := by
  induction xs generalizing last st with
  | nil =>
      have hst : Function.update (Function.update st src []) dst
          ((([] : List (Φ src)).map (fun x => g (e x))).reverse ++ st dst) =
          Function.update st src ([] : List (Φ src)).tail := by
        funext k
        by_cases hk : k = dst
        · subst hk
          simp [Function.update_of_ne hne.symm]
        · simp [Function.update_of_ne hk]
      rw [hst]
      cases last <;> exact Executes.loop_false rfl
  | cons x xs ih =>
      have hp := Executes.atom (.push dst (fun v : Reg S A => g (v.2.1.getD d)))
        (⟨(q, some (e x), last), Function.update st src xs⟩ : Store Φ (Reg S A))
      have hr := Executes.atom (.pop src (fun (v : Reg S A) b => (v.1, b.map e, v.2.1)))
        (⟨(q, some (e x), last), Function.update (Function.update st src xs) dst
          (g (e x) :: st dst)⟩ : Store Φ (Reg S A))
      have h₁ : (Function.update st src xs) dst = st dst := Function.update_of_ne hne.symm _ _
      have h₂ : (Function.update (Function.update st src xs) dst (g (e x) :: st dst)) src =
          xs := by
        rw [Function.update_of_ne hne, Function.update_self]
      have h₃ : Function.update (Function.update (Function.update st src xs) dst
          (g (e x) :: st dst)) src xs.tail =
          Function.update (Function.update st dst (g (e x) :: st dst)) src xs.tail := by
        rw [Function.update_comm hne, Function.update_idem]
      have h₄ : Function.update (Function.update (Function.update st dst (g (e x) :: st dst))
          src []) dst ((xs.map (fun x => g (e x))).reverse ++
            (Function.update st dst (g (e x) :: st dst)) dst) =
          Function.update (Function.update st src []) dst
            (((x :: xs).map (fun x => g (e x))).reverse ++ st dst) := by
        rw [Function.update_comm hne.symm, Function.update_idem, Function.update_self]
        simp
      simp only [Op.apply, h₁, Option.getD_some] at hp
      simp only [Op.apply, h₂, h₃] at hr
      have hl := Executes.loop_true (b := fun v : Reg S A => v.2.1.isSome) rfl
        (Executes.seq hp hr) (ih (some (e x)) (Function.update st dst (g (e x) :: st dst)))
      rw [h₄] at hl
      have hc : 1 + 1 + (3 * xs.length + 1) + 1 = 3 * (x :: xs).length + 1 := by
        simp only [List.length_cons]
        omega
      have hlast : ((xs.map e).reverse ++ (some (e x)).toList).head? =
          (((x :: xs).map e).reverse ++ last.toList).head? := by
        simp [List.head?_append]
      rw [hc, hlast] at hl
      exact hl

/-- `move` empties the stack `src`, holding `xs`, and puts the translation of `xs`, reversed,
on top of the stack `dst`, in `3 * |xs| + 3` steps. Afterwards no letter is in transit, and
the last letter moved is the first letter of the reversed translation of `xs` by `e`. -/
theorem move_executes (src dst : K) (hne : src ≠ dst) (e : Φ src → A) (g : A → Φ dst) (d : A)
    (v : Reg S A) (st : (k : K) → List (Φ k)) :
    Executes (move S src dst e g d) ⟨v, st⟩
      ⟨(v.1, none, ((st src).map e).reverse.head?),
        Function.update (Function.update st src [])
          dst (((st src).map (fun x => g (e x))).reverse ++ st dst)⟩
      (3 * (st src).length + 3) := by
  have h₀ := Executes.atom (.load (fun v : Reg S A => (v.1, none, none)))
    (⟨v, st⟩ : Store Φ (Reg S A))
  have h₁ := Executes.atom (.pop src (fun (v : Reg S A) b => (v.1, b.map e, v.2.1)))
    (⟨(v.1, none, none), st⟩ : Store Φ (Reg S A))
  have h₂ := move_loop_executes (S := S) src dst hne e g d v.1 (st src) none st
  have hc : 1 + (1 + (3 * (st src).length + 1)) = 3 * (st src).length + 3 := by omega
  simp only [Op.apply] at h₀ h₁
  simp only [Option.toList_none, List.append_nil] at h₂
  rw [← hc]
  exact Executes.seq h₀ (Executes.seq h₁ h₂)

end Moving

namespace DoWhile

/- The stack alphabets below are families defined by cases; `simp` rewrites `Function.update`
on such families only with this option. -/
set_option backward.isDefEq.respectTransparency false

open Lax434930Proofs.TM2Composition (single single_same single_nil update_single)
open Lax434930Proofs.InclusionAux.TimeCompiler.StackProgram
open Lax238815Proofs.PolyTimeBasics.Transducer (twoStacks update_input update_output
  twoStacks_false twoStacks_true)
open Lax238815Proofs.PolyTimeClosure.Sandwich (join join_inl join_inr update_inl update_inr)
open Moving

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin FinTM2.Γk₀Fin

variable (M : FinTM2) (Γ : Type)

/-- The alphabets of the two extra stacks: the input stack holds letters of `Γ`, the output
stack input letters of `M`. -/
abbrev Extra : Bool → Type :=
  Transducer.Alphabet Γ (M.Γ M.k₀)

/-- The stack alphabets of the machine: those of `M` and those of the two extra stacks. -/
abbrev Stacks : M.K ⊕ Bool → Type :=
  Sandwich.Alphabet M (Extra M Γ)

/-- The programs of the machine. -/
abbrev Prog := Program (Stacks M Γ) (Reg M.σ (M.Γ M.k₀))

variable {Γ}

/-- The stacks of `M` together with the input stack and the output stack. -/
def layout (st : (k : M.K) → List (M.Γ k)) (i : List Γ) (o : List (M.Γ M.k₀)) :
    (k : M.K ⊕ Bool) → List (Stacks M Γ k) :=
  join M (Extra M Γ) st (twoStacks i o)

variable (Γ)

/-- Move the input stack to the output stack, translating the letters by `e`. -/
def loadInput (e : Γ → M.Γ M.k₀) (d : M.Γ M.k₀) : Prog M Γ :=
  move M.σ (.inr false) (.inr true) e (fun a => a) d

/-- Move the output stack to the input stack of `M`. -/
def feed (d : M.Γ M.k₀) : Prog M Γ :=
  move M.σ (.inr true) (.inl M.k₀) (fun a => a) (fun a => a) d

/-- Move the output stack of `M` to the output stack, translating the letters by `e`. -/
def collect (e : M.Γ M.k₁ → M.Γ M.k₀) (d : M.Γ M.k₀) : Prog M Γ :=
  move M.σ (.inl M.k₁) (.inr true) e (fun a => a) d

/-- Move the input stack of `M` to the output stack. -/
def unload (d : M.Γ M.k₀) : Prog M Γ :=
  move M.σ (.inl M.k₀) (.inr true) (fun a => a) (fun a => a) d

variable {Γ}

/-- `loadInput` moves the input `u`, translated and reversed, to the empty output stack in
`3 * |u| + 3` steps. -/
theorem loadInput_executes (e : Γ → M.Γ M.k₀) (d : M.Γ M.k₀) (v : Reg M.σ (M.Γ M.k₀))
    (u : List Γ) :
    Executes (loadInput M Γ e d) ⟨v, layout M (fun _ => []) u []⟩
      ⟨(v.1, none, (u.map e).reverse.head?), layout M (fun _ => []) [] (u.map e).reverse⟩
      (3 * u.length + 3) := by
  have h := move_executes (S := M.σ) (Φ := Stacks M Γ) (.inr false) (.inr true) (by simp) e
    (fun a => a) d v (layout M (fun _ => []) u [])
  have hst : Function.update (Function.update (layout M (fun _ => []) u []) (.inr false) [])
      (.inr true) ((u.map e).reverse ++ []) = layout M (fun _ => []) [] (u.map e).reverse := by
    rw [layout, update_inr, update_inr, update_input, update_output, List.append_nil]
    rfl
  exact hst ▸ h

/-- `feed` moves the output stack `zs`, reversed, to the empty input stack of `M` in
`3 * |zs| + 3` steps, and remembers the first letter of the word on the input stack. -/
theorem feed_executes (d : M.Γ M.k₀) (v : Reg M.σ (M.Γ M.k₀)) (zs : List (M.Γ M.k₀)) :
    Executes (feed M Γ d) ⟨v, layout M (fun _ => []) [] zs⟩
      ⟨(v.1, none, zs.reverse.head?), layout M (single M.Γ M.k₀ zs.reverse) ([] : List Γ) []⟩
      (3 * zs.length + 3) := by
  have h : Executes (feed M Γ d) ⟨v, layout M (fun _ => []) [] zs⟩
      ⟨(v.1, none, (zs.map fun a => a).reverse.head?),
        Function.update (Function.update (layout M (fun _ => []) ([] : List Γ) zs)
          (.inr true) []) (.inl M.k₀) ((zs.map fun a => a).reverse ++ [])⟩
      (3 * zs.length + 3) :=
    move_executes (S := M.σ) (Φ := Stacks M Γ) (.inr true) (.inl M.k₀) (by simp)
      (fun a => a) (fun a => a) d v (layout M (fun _ => []) ([] : List Γ) zs)
  have hst : Function.update (Function.update (layout M (fun _ => []) ([] : List Γ) zs)
      (.inr true) []) (.inl M.k₀) (zs.reverse ++ []) =
      layout M (single M.Γ M.k₀ zs.reverse) ([] : List Γ) [] := by
    rw [layout, update_inr, update_inl, update_output, List.append_nil]
    rfl
  rw [List.map_id', hst] at h
  exact h

/-- `collect` moves the output `ys` of `M`, translated and reversed, to the empty output stack
in `3 * |ys| + 3` steps. -/
theorem collect_executes (e : M.Γ M.k₁ → M.Γ M.k₀) (d : M.Γ M.k₀)
    (v : Reg M.σ (M.Γ M.k₀)) (ys : List (M.Γ M.k₁)) :
    Executes (collect M Γ e d) ⟨v, layout M (single M.Γ M.k₁ ys) ([] : List Γ) []⟩
      ⟨(v.1, none, (ys.map e).reverse.head?),
        layout M (fun _ => []) ([] : List Γ) (ys.map e).reverse⟩
      (3 * ys.length + 3) := by
  have h := move_executes (S := M.σ) (Φ := Stacks M Γ) (.inl M.k₁) (.inr true) (by simp) e
    (fun a => a) d v (layout M (single M.Γ M.k₁ ys) ([] : List Γ) [])
  have hst : Function.update (Function.update (layout M (single M.Γ M.k₁ ys) ([] : List Γ) [])
      (.inl M.k₁) []) (.inr true) ((ys.map e).reverse ++ []) =
      layout M (fun _ => []) ([] : List Γ) (ys.map e).reverse := by
    rw [layout, update_inl, update_inr, update_output, List.append_nil, update_single,
      single_nil]
    rfl
  simp only [layout, join_inl, join_inr, single_same, twoStacks_true] at h
  simp only [layout] at hst ⊢
  exact hst ▸ h

/-- `unload` moves the word `xs` on the input stack of `M`, reversed, to the empty output
stack in `3 * |xs| + 3` steps. -/
theorem unload_executes (d : M.Γ M.k₀) (v : Reg M.σ (M.Γ M.k₀)) (xs : List (M.Γ M.k₀)) :
    Executes (unload M Γ d) ⟨v, layout M (single M.Γ M.k₀ xs) ([] : List Γ) []⟩
      ⟨(v.1, none, xs.reverse.head?), layout M (fun _ => []) ([] : List Γ) xs.reverse⟩
      (3 * xs.length + 3) := by
  have h : Executes (unload M Γ d) ⟨v, layout M (single M.Γ M.k₀ xs) ([] : List Γ) []⟩
      ⟨(v.1, none, (xs.map fun a => a).reverse.head?),
        Function.update (Function.update (layout M (single M.Γ M.k₀ xs) ([] : List Γ) [])
          (.inl M.k₀) []) (.inr true) ((xs.map fun a => a).reverse ++ [])⟩
      (3 * xs.length + 3) := by
    have h := move_executes (S := M.σ) (Φ := Stacks M Γ) (.inl M.k₀) (.inr true) (by simp)
      (fun a => a) (fun a => a) d v (layout M (single M.Γ M.k₀ xs) ([] : List Γ) [])
    simp only [layout, join_inl, join_inr, single_same, twoStacks_true] at h
    exact h
  have hst : Function.update (Function.update (layout M (single M.Γ M.k₀ xs) ([] : List Γ) [])
      (.inl M.k₀) []) (.inr true) (xs.reverse ++ []) =
      layout M (fun _ => []) ([] : List Γ) xs.reverse := by
    rw [layout, update_inl, update_inr, update_output, List.append_nil, update_single,
      single_nil]
    rfl
  rw [List.map_id', hst] at h
  exact h

/-- Only the input stack non-empty, as contents of the two extra stacks. -/
theorem single_input (u : List Γ) :
    single (Extra M Γ) false u = twoStacks u ([] : List (M.Γ M.k₀)) := by
  funext j
  cases j <;> simp [single, twoStacks]

/-- Only the output stack non-empty, as contents of the two extra stacks. -/
theorem single_output (v : List (M.Γ M.k₀)) :
    single (Extra M Γ) true v = twoStacks ([] : List Γ) v := by
  funext j
  cases j <;> simp [single, twoStacks]

/-- The first program moves the input `u`, translated by `e`, to the input stack of `M`
through the output stack, in `6 * |u| + 6` steps, and remembers its first letter. -/
theorem prepare_executes (e : Γ → M.Γ M.k₀) (d : M.Γ M.k₀) (v : Reg M.σ (M.Γ M.k₀))
    (u : List Γ) :
    Executes (.seq (loadInput M Γ e d) (feed M Γ d)) ⟨v, layout M (fun _ => []) u []⟩
      ⟨(v.1, none, (u.map e).head?), layout M (single M.Γ M.k₀ (u.map e)) ([] : List Γ) []⟩
      (6 * u.length + 6) := by
  have h₁ := loadInput_executes M e d v u
  have h₂ := feed_executes (Γ := Γ) M d (v.1, none, (u.map e).reverse.head?) (u.map e).reverse
  have hc : 3 * u.length + 3 + (3 * (u.map e).reverse.length + 3) = 6 * u.length + 6 := by
    simp only [List.length_reverse, List.length_map]
    omega
  rw [List.reverse_reverse] at h₂
  rw [← hc]
  exact Executes.seq h₁ h₂

/-- The program run after every round moves the output `ys` of `M`, translated by `e`, to
the input stack of `M` through the output stack, in `6 * |ys| + 6` steps, and remembers its
first letter. -/
theorem recycle_executes (e : M.Γ M.k₁ → M.Γ M.k₀) (d : M.Γ M.k₀) (v : Reg M.σ (M.Γ M.k₀))
    (ys : List (M.Γ M.k₁)) :
    Executes (.seq (collect M Γ e d) (feed M Γ d))
      ⟨v, layout M (single M.Γ M.k₁ ys) ([] : List Γ) []⟩
      ⟨(v.1, none, (ys.map e).head?), layout M (single M.Γ M.k₀ (ys.map e)) ([] : List Γ) []⟩
      (6 * ys.length + 6) := by
  have h₁ := collect_executes (Γ := Γ) M e d v ys
  have h₂ := feed_executes (Γ := Γ) M d (v.1, none, (ys.map e).reverse.head?)
    (ys.map e).reverse
  have hc : 3 * ys.length + 3 + (3 * (ys.map e).reverse.length + 3) = 6 * ys.length + 6 := by
    simp only [List.length_reverse, List.length_map]
    omega
  rw [List.reverse_reverse] at h₂
  rw [← hc]
  exact Executes.seq h₁ h₂

/-- The last program moves the word `xs` on the input stack of `M`, reversed, to the output
stack and clears the register, in `3 * |xs| + 4` steps. -/
theorem finish_executes (d : M.Γ M.k₀) (v : Reg M.σ (M.Γ M.k₀)) (xs : List (M.Γ M.k₀)) :
    Executes (.seq (unload M Γ d) (reset (Stacks M Γ) M.σ (M.Γ M.k₀)))
      ⟨v, layout M (single M.Γ M.k₀ xs) ([] : List Γ) []⟩
      ⟨(v.1, none, none), layout M (fun _ => []) ([] : List Γ) xs.reverse⟩
      (3 * xs.length + 4) := by
  have h₁ := unload_executes (Γ := Γ) M d v xs
  have h₂ := Executes.atom (.load (fun v : Reg M.σ (M.Γ M.k₀) => (v.1, none, none)))
    (⟨(v.1, none, xs.reverse.head?), layout M (fun _ => []) ([] : List Γ) xs.reverse⟩ :
      Store (Stacks M Γ) (Reg M.σ (M.Γ M.k₀)))
  have hc : 3 * xs.length + 3 + 1 = 3 * xs.length + 4 := by omega
  rw [← hc]
  exact Executes.seq h₁ h₂

end DoWhile

/- The input and output alphabets of the machine below are `Γ` and the input alphabet of the
given machine only after unfolding a family defined by cases; rewriting accepts this only with
the option. -/
set_option backward.isDefEq.respectTransparency false in
open DoWhile Moving Lax434930Proofs.InclusionAux.TimeCompiler.StackProgram
  Lax238815Proofs.PolyTimeBasics.Transducer in
/-- The loop machine in its raw form. Let `F` be computable in polynomial time on words over
`A`, let `ι` send the letters of the input alphabet `Γ` to `A`, and let `cont` be a test on
letters. On the input `w`, apply `F` to the image of `w` under `ι` once, and then again as
long as the current word has a first letter that satisfies `cont`. If this takes
`rounds w + 1` applications, where `rounds w` and the lengths of all the words met are at most
`q(|w|)` for a polynomial `q`, then the function writing the last word, reversed, is computable
in polynomial time. -/
theorem polyTime_doWhile_reverse {Γ A : Type} [Fintype Γ] {F : List A → List A}
    (hF : PolyTime F) (ι : Γ → A) (cont : A → Bool) {rounds : List Γ → ℕ} {q : Polynomial ℕ}
    (hcont : ∀ w i, i < rounds w → headIs cont (F^[i + 1] (w.map ι)) = true)
    (hstop : ∀ w, headIs cont (F^[rounds w + 1] (w.map ι)) = false)
    (hrounds : ∀ w, rounds w ≤ q.eval w.length)
    (hlen : ∀ w i, i ≤ rounds w + 1 → (F^[i] (w.map ι)).length ≤ q.eval w.length) :
    PolyTime (fun w : List Γ => (F^[rounds w + 1] (w.map ι)).reverse) := by
  obtain ⟨h⟩ := hF
  rcases isEmpty_or_nonempty A with hA | ⟨⟨a₀⟩⟩
  · refine polyTime_of_eq (polyTime_const (Γ := Γ) ([] : List A)) fun w => ?_
    cases hw : (F^[rounds w + 1] (w.map ι)).reverse with
    | nil => rfl
    | cons x xs => exact (hA.false x).elim
  let M := h.tm
  have : Fintype (M.Γ M.k₀) := M.Γk₀Fin
  have : Fintype M.σ := M.σFin
  have : Fintype (Extra M Γ false) := ‹Fintype Γ›
  let toM : A → M.Γ M.k₀ := h.inputAlphabet.invFun
  let d : M.Γ M.k₀ := toM a₀
  let e₂ : M.Γ M.k₁ → M.Γ M.k₀ := fun y => toM (h.outputAlphabet y)
  let pre : Prog M Γ := .seq (loadInput M Γ (fun x => toM (ι x)) d) (feed M Γ d)
  let mid : Prog M Γ := .seq (collect M Γ e₂ d) (feed M Γ d)
  let fin : Prog M Γ := .seq (unload M Γ d) (reset (Stacks M Γ) M.σ (M.Γ M.k₀))
  let test : Reg M.σ (M.Γ M.k₀) → Bool :=
    fun v => v.2.2.elim false (fun a => cont (h.inputAlphabet a))
  let T := LoopMachine.machine M (Extra M Γ) pre mid fin test false true (none, none)
  let p : Polynomial ℕ :=
    C 6 * X + C 10 + (q + 1) * (h.time.comp q + C 6 * q + C 7) + C 3 * q
  suffices H : ∀ w : List Γ, Nonempty (TM2OutputsInTime T (List.map id w)
      (some (List.map toM (id (F^[rounds w + 1] (w.map ι)).reverse))) (p.eval w.length)) from
    ⟨{ tm := T
       inputAlphabet := Equiv.refl _
       outputAlphabet := h.inputAlphabet
       time := p
       outputsFun := fun w => (H w).some }⟩
  intro w
  rw [List.map_id]
  let z : ℕ → List A := fun i => F^[i] (w.map ι)
  have hz : ∀ i, z (i + 1) = F (z i) := fun i => Function.iterate_succ_apply' F i _
  have htoM : ∀ x : List A, ((x.map toM).head?).elim false
      (fun a => cont (h.inputAlphabet a)) = headIs cont x := by
    intro x
    cases x <;> simp [headIs, toM]
  have hq : ∀ i, i ≤ rounds w + 1 → (z i).length ≤ q.eval w.length := hlen w
  obtain ⟨res⟩ := LoopMachine.outputs M (Extra M Γ) pre mid fin test false true (none, none)
    (rounds w) (fun i => (z i).map toM) (fun i => (z (i + 1)).map h.outputAlphabet.invFun)
    (fun i => (none, ((z i).map toM).head?)) (e := twoStacks [] [])
    (a := 6 * w.length + 6) (c := 3 * (z (rounds w + 1)).length + 4)
    (B := h.time.eval (q.eval w.length) + 6 * q.eval w.length + 7)
    (u := w) (v := ((z (rounds w + 1)).map toM).reverse)
    (by
      have hp := prepare_executes M (fun x => toM (ι x)) d (M.initialState, none, none) w
      rw [single_input]
      simpa only [z, Function.iterate_zero, id, List.map_map, Function.comp_def, layout]
        using hp)
    (by
      intro i hi
      refine ⟨h.time.eval (z i).length, 6 * (z (i + 1)).length + 6, ?_, ⟨?_⟩, ?_⟩
      · have h₁ := Lax434930Proofs.PolynomialComposition.eval_mono h.time (hq i (by omega))
        have h₂ := hq (i + 1) (by omega)
        omega
      · have hr := h.outputsFun (z i)
        rw [← hz i] at hr
        exact hr
      · have hm := recycle_executes (Γ := Γ) M e₂ d
          (M.initialState, none, ((z i).map toM).head?)
          ((z (i + 1)).map h.outputAlphabet.invFun)
        have he : ((z (i + 1)).map h.outputAlphabet.invFun).map e₂ = (z (i + 1)).map toM := by
          simp [e₂, List.map_map, Function.comp_def]
        rw [he, List.length_map] at hm
        exact hm)
    (by
      intro i hi
      change ((z (i + 1)).map toM).head?.elim false _ = true
      rw [htoM]
      exact hcont w i hi)
    (by
      change ((z (rounds w + 1)).map toM).head?.elim false _ = false
      rw [htoM]
      exact hstop w)
    (by
      have hf := finish_executes (Γ := Γ) M d
        (M.initialState, none, ((z (rounds w + 1)).map toM).head?)
        ((z (rounds w + 1)).map toM)
      rw [single_output]
      rw [List.length_map] at hf
      exact hf)
  rw [← List.map_reverse] at res
  refine ⟨⟨res.toEvalsTo, res.steps_le_m.trans ?_⟩⟩
  have h₁ := hrounds w
  have h₂ := hq (rounds w + 1) le_rfl
  have h₃ := Nat.mul_le_mul_right
    (h.time.eval (q.eval w.length) + 6 * q.eval w.length + 7) (Nat.add_le_add_right h₁ 1)
  simp only [p, eval_add, eval_mul, eval_C, eval_X, eval_comp, eval_one]
  omega


end Lax238815Proofs.PolyTimeIteration
