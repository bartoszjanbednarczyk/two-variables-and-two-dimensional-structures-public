import Lax238815Proofs.PolyTimeBasics

/-!
# Sequential transducers are computable in polynomial time

A *sequential transducer* reads a word letter by letter from left to right; in a state `s` on a
letter `x` it writes the word `out s x` and moves to the state `step s x`, and at the end of the
word it writes `fin s`. With finitely many states and a finite input alphabet, the function it
computes (`transduce`) is computable in polynomial time
(`polyTime_transduce`). The output alphabet is arbitrary.

The machine works in two passes, each a structured stack program compiled by lax-434930. The
first pass replaces every letter by the pair of the current state and the letter, and adds the
final state at the end; this reverses the word. The second pass replaces each pair by the word
written at that moment, and reverses again.
-/

namespace Lax238815Proofs.PolyTimeClosure

open Turing Polynomial
open Lax238815.PolynomialTime Lax434930.PolynomialTime
open Lax238815Proofs.PolyTimeBasics

variable {Γ Δ σ : Type}

/-- The word written by the sequential transducer with transition function `step`, output
function `out` and final output function `fin`, started in the state `s` on a word. -/
def transduce (step : σ → Γ → σ) (out : σ → Γ → List Δ) (fin : σ → List Δ) :
    σ → List Γ → List Δ
  | s, [] => fin s
  | s, x :: xs => out s x ++ transduce step out fin (step s x) xs

/-- On the empty word a transducer writes its final output. -/
@[simp] theorem transduce_nil (step : σ → Γ → σ) (out : σ → Γ → List Δ) (fin : σ → List Δ)
    (s : σ) : transduce step out fin s [] = fin s :=
  rfl

/-- On a word `x :: xs` a transducer writes its output on `x` and continues on `xs` from the
next state. -/
@[simp] theorem transduce_cons (step : σ → Γ → σ) (out : σ → Γ → List Δ) (fin : σ → List Δ)
    (s : σ) (x : Γ) (xs : List Γ) :
    transduce step out fin s (x :: xs) = out s x ++ transduce step out fin (step s x) xs :=
  rfl

/-- From a state that no letter leaves, a transducer writes the concatenation of its outputs
on the letters, followed by its final output. -/
theorem transduce_of_absorbing (step : σ → Γ → σ) (out : σ → Γ → List Δ) (fin : σ → List Δ)
    (s : σ) (hs : ∀ x, step s x = s) (w : List Γ) :
    transduce step out fin s w = w.flatMap (out s) ++ fin s := by
  induction w with
  | nil => rfl
  | cons x xs ih => simp [hs, ih]

/-- A transducer run on `u ++ v` writes its outputs on the letters of `u` and continues on `v`
from the state reached after `u`. -/
theorem transduce_append (step : σ → Γ → σ) (out : σ → Γ → List Δ) (fin : σ → List Δ)
    (s : σ) (u v : List Γ) :
    transduce step out fin s (u ++ v) =
      transduce step out (fun _ => []) s u ++ transduce step out fin (u.foldl step s) v := by
  induction u generalizing s with
  | nil => rfl
  | cons x xs ih => simp [ih]

namespace Transduce

/- The stack alphabets below are a family defined by cases; `simp` rewrites `Function.update`
on such a family only with this option. -/
set_option backward.isDefEq.respectTransparency false

open Transducer Lax434930Proofs.InclusionAux.TimeCompiler.StackProgram

/-- The pairs of a state and a letter met by a transducer started in the state `s` on a
word. -/
def marks (step : σ → Γ → σ) : σ → List Γ → List (σ × Option Γ)
  | _, [] => []
  | s, x :: xs => (s, some x) :: marks step (step s x) xs

/-- The annotated word: the pairs of a state and a letter met by the transducer, followed by
the final state. -/
def annotated (step : σ → Γ → σ) (s : σ) (w : List Γ) : List (σ × Option Γ) :=
  marks step s w ++ [(w.foldl step s, none)]

/-- The word written at one position of the annotated word. -/
def written (out : σ → Γ → List Δ) (fin : σ → List Δ) (p : σ × Option Γ) : List Δ :=
  p.2.elim (fin p.1) (out p.1)

/-- The word written by a transducer is the concatenation of the words written at the
positions of the annotated word. -/
theorem flatMap_annotated (step : σ → Γ → σ) (out : σ → Γ → List Δ) (fin : σ → List Δ)
    (s : σ) (w : List Γ) :
    (annotated step s w).flatMap (written out fin) = transduce step out fin s w := by
  induction w generalizing s with
  | nil => simp [annotated, marks, written]
  | cons x xs ih =>
      have h := ih (step s x)
      simp only [annotated, List.flatMap_append] at h
      simp [annotated, marks, written, ← h]

/-- Move to the next state on the letter held in the register, if there is one, and pop the
input stack into the register. -/
def advance (step : σ → Γ → σ) : Program (Alphabet Γ (σ × Option Γ)) (σ × Option Γ) :=
  .atom (.pop false (fun s b => (s.2.elim s.1 (step s.1), b)))

/-- Push the pair of the state and the register on the output stack. -/
def mark : Program (Alphabet Γ (σ × Option Γ)) (σ × Option Γ) :=
  .atom (.push true (fun s => s))

/-- The first pass: write the annotated word, reversed, on the output stack. -/
def annotate (step : σ → Γ → σ) (s₀ : σ) : Program (Alphabet Γ (σ × Option Γ)) (σ × Option Γ) :=
  .seq (advance step) (.seq (.loop (fun s => s.2.isSome) (.seq mark (advance step)))
    (.seq mark (.atom (.load (fun _ => (s₀, none))))))

/-- `advance` removes the top letter of the input stack, if any, stores it in the register,
and applies the transition on the letter that was in the register. -/
theorem advance_executes (step : σ → Γ → σ) (s : σ × Option Γ) (xs : List Γ)
    (ys : List (σ × Option Γ)) :
    Executes (advance step) ⟨s, twoStacks xs ys⟩
      ⟨(s.2.elim s.1 (step s.1), xs.head?), twoStacks xs.tail ys⟩ 1 := by
  have h := Executes.atom (.pop false (fun s b => (s.2.elim s.1 (step s.1), b)))
    (⟨s, twoStacks xs ys⟩ : Store (Alphabet Γ (σ × Option Γ)) (σ × Option Γ))
  simpa only [Op.apply, update_input, twoStacks_false] using! h

/-- `mark` puts the pair of the state and the register on top of the output stack. -/
theorem mark_executes (s : σ × Option Γ) (xs : List Γ) (ys : List (σ × Option Γ)) :
    Executes (mark (Γ := Γ) (σ := σ)) ⟨s, twoStacks xs ys⟩ ⟨s, twoStacks xs (s :: ys)⟩ 1 := by
  have h := Executes.atom (.push true (fun s => s))
    (⟨s, twoStacks xs ys⟩ : Store (Alphabet Γ (σ × Option Γ)) (σ × Option Γ))
  simpa only [Op.apply, update_output, twoStacks_true] using! h

/-- After a first `advance` on the input stack `xs`, the loop of `annotate` puts the pairs met
on `xs`, reversed, on top of the output stack in `3 * |xs| + 1` steps. -/
theorem annotate_loop_executes (step : σ → Γ → σ) (s : σ) (xs : List Γ)
    (ys : List (σ × Option Γ)) :
    Executes (.loop (fun s => s.2.isSome) (.seq mark (advance step)))
      ⟨(s, xs.head?), twoStacks xs.tail ys⟩
      ⟨(xs.foldl step s, none), twoStacks [] ((marks step s xs).reverse ++ ys)⟩
      (3 * xs.length + 1) := by
  induction xs generalizing s ys with
  | nil => exact Executes.loop_false rfl
  | cons x xs ih =>
      have hl := Executes.loop_true (b := fun s : σ × Option Γ => s.2.isSome) rfl
        (Executes.seq (mark_executes (s, some x) xs ys)
          (advance_executes step (s, some x) xs ((s, some x) :: ys)))
        (ih (step s x) ((s, some x) :: ys))
      have hc : 1 + 1 + (3 * xs.length + 1) + 1 = 3 * (xs.length + 1) + 1 := by omega
      simpa only [List.head?_cons, List.tail_cons, marks, List.reverse_cons, List.append_assoc,
        List.singleton_append, List.length_cons, List.foldl_cons, Option.elim_some, hc] using hl

/-- `annotate` empties the input stack `w` and leaves the annotated word, reversed, on the
output stack, in `3 * |w| + 4` steps. -/
theorem annotate_executes (step : σ → Γ → σ) (s₀ : σ) (w : List Γ) :
    Executes (annotate step s₀) ⟨(s₀, none), twoStacks w []⟩
      ⟨(s₀, none), twoStacks [] (annotated step s₀ w).reverse⟩ (3 * w.length + 4) := by
  have h₁ := advance_executes step (s₀, none) w []
  have h₂ := annotate_loop_executes step s₀ w []
  have h₃ := mark_executes (w.foldl step s₀, (none : Option Γ)) []
    ((marks step s₀ w).reverse ++ [])
  have h₄ := Executes.atom (.load (fun _ => (s₀, (none : Option Γ))))
    (⟨(w.foldl step s₀, none), twoStacks [] ((w.foldl step s₀, none) ::
      ((marks step s₀ w).reverse ++ []))⟩ : Store (Alphabet Γ (σ × Option Γ)) (σ × Option Γ))
  have h := Executes.seq h₁ (Executes.seq h₂ (Executes.seq h₃ h₄))
  have hc : 1 + (3 * w.length + 1 + (1 + 1)) = 3 * w.length + 4 := by omega
  simpa only [Op.apply, annotated, List.reverse_append, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.append_nil, List.singleton_append, Option.elim_none, hc] using! h

/-- Push the first `n` letters of the word `h s` on the output stack, the first letter first.
The letter `d` only makes the pushed letter defined beyond the end of the word, where nothing
is pushed. -/
def pushWord {τ : Type} (h : τ → List Δ) (d : Δ) : ℕ → Program (Alphabet Γ Δ) τ
  | 0 => .atom (.load id)
  | n + 1 => .seq (pushWord h d n)
      (.branch (fun s => decide (n < (h s).length))
        (.atom (.push true (fun s => (h s).getD n d))) (.atom (.load id)))

/-- `pushWord h d n` puts the first `n` letters of `h s`, reversed, on top of the output stack
in `2 * n + 1` steps. -/
theorem pushWord_executes {τ : Type} (h : τ → List Δ) (d : Δ) (n : ℕ) (s : τ) (xs : List Γ)
    (ys : List Δ) :
    Executes (pushWord (Γ := Γ) h d n) ⟨s, twoStacks xs ys⟩
      ⟨s, twoStacks xs (((h s).take n).reverse ++ ys)⟩ (2 * n + 1) := by
  induction n with
  | zero => exact Executes.atom (.load id) _
  | succ n ih =>
      have hc : 2 * n + 1 + (1 + 1) = 2 * (n + 1) + 1 := by omega
      by_cases hn : n < (h s).length
      · have hp := Executes.atom (.push true (fun s : τ => (h s).getD n d))
          (⟨s, twoStacks xs (((h s).take n).reverse ++ ys)⟩ : Store (Alphabet Γ Δ) τ)
        simp only [Op.apply, update_output, twoStacks_true] at hp
        have hb := Executes.branch_true (q := .atom (.load id))
          (b := fun s : τ => decide (n < (h s).length)) (by simpa using hn) hp
        have ht : ((h s).take (n + 1)).reverse ++ ys =
            (h s).getD n d :: (((h s).take n).reverse ++ ys) := by
          rw [List.take_add_one, List.getElem?_eq_getElem hn, List.getD_eq_getElem _ d hn]
          simp only [Option.toList_some, List.reverse_append, List.reverse_singleton,
            List.cons_append, List.nil_append]
        rw [ht, ← hc]
        exact Executes.seq ih hb
      · have hp := Executes.atom (.load id)
          (⟨s, twoStacks xs (((h s).take n).reverse ++ ys)⟩ : Store (Alphabet Γ Δ) τ)
        have hb := Executes.branch_false (p := .atom (.push true (fun s : τ => (h s).getD n d)))
          (b := fun s : τ => decide (n < (h s).length)) (by simpa using hn) hp
        have ht : (h s).take (n + 1) = (h s).take n := by
          rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
        rw [ht, ← hc]
        exact Executes.seq ih hb

/-- The second pass: replace every letter `x` of the input stack by the word `h x`, pushing
the words on the output stack. -/
def expand (h : Γ → List Δ) (d : Δ) (n : ℕ) : Program (Alphabet Γ Δ) (Option Γ) :=
  .seq read (.loop (fun s => s.isSome)
    (.seq (pushWord (fun s : Option Γ => s.elim [] h) d n) read))

/-- After a first `read` on the input stack `xs`, the loop of `expand` puts the concatenation
of the words `h x`, reversed, on top of the output stack in `(2 * n + 3) * |xs| + 1` steps, if
`n` bounds the lengths of the words. -/
theorem expand_loop_executes (h : Γ → List Δ) (d : Δ) (n : ℕ) (hn : ∀ x, (h x).length ≤ n)
    (xs : List Γ) (ys : List Δ) :
    Executes (.loop (fun s => s.isSome)
        (.seq (pushWord (fun s : Option Γ => s.elim [] h) d n) (read (Γ := Γ) (Δ := Δ))))
      ⟨xs.head?, twoStacks xs.tail ys⟩ ⟨none, twoStacks [] ((xs.flatMap h).reverse ++ ys)⟩
      ((2 * n + 3) * xs.length + 1) := by
  induction xs generalizing ys with
  | nil => exact Executes.loop_false rfl
  | cons x xs ih =>
      have hp := pushWord_executes (Γ := Γ) (fun s : Option Γ => s.elim [] h) d n (some x) xs ys
      simp only [Option.elim_some, List.take_of_length_le (hn x)] at hp
      have hl := Executes.loop_true (b := fun s : Option Γ => s.isSome) rfl
        (Executes.seq hp (read_executes (some x) xs ((h x).reverse ++ ys)))
        (ih ((h x).reverse ++ ys))
      have hc : 2 * n + 1 + 1 + ((2 * n + 3) * xs.length + 1) + 1 =
          (2 * n + 3) * (xs.length + 1) + 1 := by
        rw [Nat.mul_succ]; omega
      simpa only [List.head?_cons, List.tail_cons, List.flatMap_cons, List.reverse_append,
        List.append_assoc, List.length_cons, hc] using hl

/-- `expand h d n` empties the input stack `xs` and puts the concatenation of the words `h x`,
reversed, on the output stack in `(2 * n + 3) * |xs| + 2` steps, if `n` bounds the lengths of
the words. -/
theorem expand_executes (h : Γ → List Δ) (d : Δ) (n : ℕ) (hn : ∀ x, (h x).length ≤ n)
    (s : Option Γ) (xs : List Γ) (ys : List Δ) :
    Executes (expand h d n) ⟨s, twoStacks xs ys⟩
      ⟨none, twoStacks [] ((xs.flatMap h).reverse ++ ys)⟩ ((2 * n + 3) * xs.length + 2) := by
  have hh := Executes.seq (read_executes s xs ys) (expand_loop_executes h d n hn xs ys)
  have hc : 1 + ((2 * n + 3) * xs.length + 1) = (2 * n + 3) * xs.length + 2 := by omega
  simpa only [hc] using! hh

end Transduce

open Transduce Transducer Lax434930Proofs.InclusionAux.TimeCompiler.StackProgram in
/-- Replacing every letter of a word over a finite alphabet by a word and reversing the result
is computable in polynomial time. -/
theorem polyTime_flatMap_reverse [Fintype Γ] (h : Γ → List Δ) :
    PolyTime (fun w : List Γ => (w.flatMap h).reverse) := by
  rcases isEmpty_or_nonempty Δ with hΔ | ⟨⟨d⟩⟩
  · refine polyTime_of_eq (polyTime_const (Γ := Γ) ([] : List Δ)) fun w => ?_
    cases hw : (w.flatMap h).reverse with
    | nil => rfl
    | cons x xs => exact (hΔ.false x).elim
  · have : Fintype (Alphabet Γ Δ false) := ‹Fintype Γ›
    let n : ℕ := ∑ x : Γ, (h x).length
    have hn : ∀ x, (h x).length ≤ n := fun x =>
      Finset.single_le_sum (f := fun x => (h x).length) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ x)
    apply program_polytime (Γ := Alphabet Γ Δ) (expand h d n) false true none
      (id : List Γ → List Γ) (id : List Δ → List Δ) (fun w => (w.flatMap h).reverse)
      (C (2 * n + 3) * X + C 2)
    intro w
    refine ⟨(2 * n + 3) * w.length + 2, ?_, ?_⟩
    · change _ ≤ (C (2 * n + 3) * X + C 2 : Polynomial ℕ).eval w.length
      simp only [eval_add, eval_mul, eval_C, eval_X]
      exact le_rfl
    · rw [ioStore_input, ioStore_output]
      simpa only [List.append_nil] using! expand_executes h d n hn none w []

open Transduce Transducer Lax434930Proofs.InclusionAux.TimeCompiler.StackProgram in
/-- The annotated word of a transducer with finitely many states, reversed, is computable in
polynomial time. -/
theorem polyTime_annotated_reverse [Fintype σ] [Fintype Γ] (step : σ → Γ → σ) (s₀ : σ) :
    PolyTime (fun w : List Γ => (annotated step s₀ w).reverse) := by
  have : Fintype (Alphabet Γ (σ × Option Γ) false) := ‹Fintype Γ›
  apply program_polytime (Γ := Alphabet Γ (σ × Option Γ)) (annotate step s₀) false true
    (s₀, none) (id : List Γ → List Γ) (id : List (σ × Option Γ) → List (σ × Option Γ))
    (fun w => (annotated step s₀ w).reverse) (C 3 * X + C 4)
  intro w
  refine ⟨3 * w.length + 4, ?_, ?_⟩
  · change _ ≤ (C 3 * X + C 4 : Polynomial ℕ).eval w.length
    simp only [eval_add, eval_mul, eval_C, eval_X]
    exact le_rfl
  · rw [ioStore_input, ioStore_output]
    exact annotate_executes step s₀ w

/-- The function computed by a sequential transducer with finitely many states over a finite
input alphabet is computable in polynomial time. -/
theorem polyTime_transduce [Fintype σ] [Fintype Γ] (step : σ → Γ → σ) (out : σ → Γ → List Δ)
    (fin : σ → List Δ) (s₀ : σ) : PolyTime (transduce step out fin s₀) := by
  have h₁ := polyTime_annotated_reverse step s₀
  have h₂ := polyTime_flatMap_reverse
    (fun p : σ × Option Γ => (Transduce.written out fin p).reverse)
  refine polyTime_of_eq (polyTime_comp h₁ h₂) fun w => ?_
  rw [← Transduce.flatMap_annotated step out fin s₀ w]
  simp [List.reverse_flatMap, Function.comp_def]

end Lax238815Proofs.PolyTimeClosure
