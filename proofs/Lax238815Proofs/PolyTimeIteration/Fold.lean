import Lax238815Proofs.PolyTimeIteration.DoWhile

/-!
# Loops over polynomial-time computable functions

The loop machine of `Lax238815Proofs.PolyTimeIteration.DoWhile` gives, by coding with letters
of several kinds, the usual loops for functions on words computable in polynomial time:

* `polyTime_while`: repeat a function while the first letter of the current word satisfies a
  test;
* `polyTime_foldl`: fold a family of functions, one for every letter, over a counter word;
* `polyTime_foldl_param`: the same, where every step may also read a parameter word;
* `polyTime_iterate_from`, `polyTime_iterate`: apply a function as often as a counter word is
  long;
* `polyTime_mapAccum`: read a word letter by letter with a state that is itself a word, and
  write a word at every letter;
* `polyTime_flatMap_of_polyTime`: replace every letter of a word by the value of a function,
  chosen by the letter, at a parameter word.

In each of them the lengths of all intermediate words have to be bounded by a polynomial in
the length of the input; this is a hypothesis wherever it does not follow from the others.
-/

namespace Lax238815Proofs.PolyTimeIteration

open Turing Polynomial
open Lax238815.PolynomialTime Lax434930.PolynomialTime
open Lax238815Proofs.PolyTimeBasics Lax238815Proofs.PolyTimeClosure

/-! ### Tests and a function of the first letter by transducers, and a finite case distinction -/

/-- The test whether some letter of a word over a finite alphabet satisfies a predicate, with
its answer written as a one-letter word, is computable in polynomial time. -/
theorem polyTime_any {Γ : Type} [Fintype Γ] (p : Γ → Bool) :
    PolyTime (fun w : List Γ => [w.any p]) := by
  refine polyTime_of_eq (polyTime_transduce (σ := Bool) (fun s x => s || p x)
    (fun _ _ => []) (fun s => [s]) false) fun w => ?_
  have h : ∀ (w : List Γ) (s : Bool), transduce (σ := Bool) (fun s x => s || p x)
      (fun _ _ => ([] : List Bool)) (fun s => [s]) s w = [s || w.any p] := by
    intro w
    induction w with
    | nil => intro s; simp
    | cons x xs ih => intro s; simp [ih, Bool.or_assoc]
  simpa using h w false

/-- The test whether all letters of a word over a finite alphabet satisfy a predicate, with
its answer written as a one-letter word, is computable in polynomial time. -/
theorem polyTime_all {Γ : Type} [Fintype Γ] (p : Γ → Bool) :
    PolyTime (fun w : List Γ => [w.all p]) :=
  polyTime_of_eq (polyTime_comp (polyTime_any fun x => !p x) (polyTime_map not)) fun w => by
    simp [List.all_eq_not_any_not]

/-- A function of the first letter of a word over a finite alphabet, if there is one, is
computable in polynomial time. -/
theorem polyTime_ofHead {Γ Ω : Type} [Fintype Γ] (h : Option Γ → List Ω) :
    PolyTime (fun w : List Γ => h w.head?) := by
  refine polyTime_of_eq (polyTime_transduce (σ := Option Γ) (fun s x => some (s.getD x))
    (fun _ _ => []) h none) fun w => ?_
  cases w with
  | nil => rfl
  | cons x xs =>
      rw [transduce_cons, transduce_of_absorbing _ _ _ _ (fun _ => rfl)]
      simp

/-- A test on the first letter of a word over a finite alphabet, if there is one, with its
answer written as a one-letter word, is computable in polynomial time. This is
`polyTime_ofHead` for the function `fun o => [p o]`. -/
theorem polyTime_headTest {Γ : Type} [Fintype Γ] (p : Option Γ → Bool) :
    PolyTime (fun w : List Γ => [p w.head?]) :=
  polyTime_ofHead fun o => [p o]

/-- A definition by finitely many cases is computable in polynomial time: if the index
`sel w` of the case ranges over a finite type, each test `sel w = i` is computable in
polynomial time, and so is each function `f i`, then `w ↦ f (sel w) w` is computable in
polynomial time. -/
theorem polyTime_cases {Γ Δ ι : Type} [Fintype Δ] [Fintype ι] [DecidableEq ι]
    (sel : List Γ → ι) (hsel : ∀ i, PolyTime (fun w => [decide (sel w = i)]))
    (f : ι → List Γ → List Δ) (hf : ∀ i, PolyTime (f i)) :
    PolyTime (fun w => f (sel w) w) := by
  have := finite_of_polyTime (hf (sel []))
  have := Fintype.ofFinite Γ
  have key : ∀ l : List ι, PolyTime (fun w => if sel w ∈ l then f (sel w) w else []) := by
    intro l
    induction l with
    | nil => exact polyTime_of_eq (polyTime_const (Γ := Γ) ([] : List Δ)) fun w => by simp
    | cons i l ih =>
        refine polyTime_of_eq (polyTime_cond (hsel i) (hf i) ih) fun w => ?_
        by_cases hw : sel w = i
        · simp [hw]
        · simp [hw]
  exact polyTime_of_eq (key Finset.univ.toList) fun w => by simp

/-! ### Repeating a function while a test on the first letter holds -/

namespace WhileCoding

variable {Γ Δ : Type}

/-- The current word of a loop, in letters of the second kind and followed by an end marker;
the letters of the first kind are those of the input. -/
def pack (x : List Δ) : List (Γ ⊕ Option Δ) :=
  x.map (fun d => Sum.inr (some d)) ++ [Sum.inr none]

/-- The letters of the current word in a packed word. -/
def unpack (u : List (Γ ⊕ Option Δ)) : List Δ :=
  u.filterMap (Sum.elim (fun _ => none) id)

/-- The test for the end marker. -/
def isMarker : Γ ⊕ Option Δ → Bool
  | .inr none => true
  | _ => false

/-- One round on a packed word: on an input word, pack the initial word; on a packed word,
apply the step. -/
def round (init : List Γ → List Δ) (step : List Δ → List Δ) (u : List (Γ ⊕ Option Δ)) :
    List (Γ ⊕ Option Δ) :=
  if [u.any isMarker] = [true] then pack (step (unpack u)) else pack (init (lefts u))

/-- The test of a loop on packed words: the first letter is a letter of the current word and
satisfies the test. -/
def packedTest (cont : Δ → Bool) : Γ ⊕ Option Δ → Bool :=
  Sum.elim (fun _ => false) (fun o => o.elim false cont)

/-- Unpacking a packed word gives the word back. -/
@[simp] theorem unpack_pack (x : List Δ) : unpack (pack (Γ := Γ) x) = x := by
  induction x with
  | nil => rfl
  | cons d x ih =>
      have h : unpack (pack (Γ := Γ) (d :: x)) = d :: unpack (pack (Γ := Γ) x) := rfl
      rw [h, ih]

/-- A packed word contains the end marker. -/
@[simp] theorem any_isMarker_pack (x : List Δ) :
    (pack (Γ := Γ) x).any isMarker = true := by
  simp [pack, isMarker]

/-- An input word does not contain the end marker. -/
@[simp] theorem any_isMarker_input (w : List Γ) :
    (w.map (Sum.inl : Γ → Γ ⊕ Option Δ)).any isMarker = false := by
  induction w with
  | nil => rfl
  | cons x xs ih => simp [isMarker]

/-- The length of a packed word. -/
@[simp] theorem length_pack (x : List Δ) : (pack (Γ := Γ) x).length = x.length + 1 := by
  simp [pack]

/-- The test of the loop on a packed word is the test on the word. -/
theorem headIs_pack (cont : Δ → Bool) (x : List Δ) :
    headIs (packedTest (Γ := Γ) cont) (pack x) = headIs cont x := by
  cases x <;> rfl

/-- A round on an input word packs the initial word. -/
theorem round_input (init : List Γ → List Δ) (step : List Δ → List Δ) (w : List Γ) :
    round init step (w.map Sum.inl) = pack (init w) := by
  unfold round
  rw [any_isMarker_input]
  simp

/-- A round on a packed word applies the step. -/
theorem round_pack (init : List Γ → List Δ) (step : List Δ → List Δ) (x : List Δ) :
    round init step (pack x) = pack (step x) := by
  unfold round
  rw [any_isMarker_pack]
  simp

/-- After `i + 1` rounds on an input word, the packed word holds the `i`-th iterate of the
step on the initial word. -/
theorem iterate_round (init : List Γ → List Δ) (step : List Δ → List Δ) (w : List Γ) (i : ℕ) :
    (round init step)^[i + 1] (w.map Sum.inl) = pack (step^[i] (init w)) := by
  induction i with
  | zero => simp [round_input]
  | succ i ih => rw [Function.iterate_succ_apply', ih, round_pack, Function.iterate_succ_apply']

/-- A round is computable in polynomial time if the initial function and the step are. -/
theorem polyTime_round [Fintype Γ] [Fintype Δ] {init : List Γ → List Δ}
    {step : List Δ → List Δ} (hinit : PolyTime init) (hstep : PolyTime step) :
    PolyTime (round init step) := by
  have hpack : PolyTime (pack : List Δ → List (Γ ⊕ Option Δ)) :=
    polyTime_append_const (polyTime_map _) _
  have hunpack : PolyTime (unpack : List (Γ ⊕ Option Δ) → List Δ) := polyTime_filterMap _
  have hlefts : PolyTime (lefts : List (Γ ⊕ Option Δ) → List Γ) := polyTime_filterMap _
  exact polyTime_cond (polyTime_any isMarker)
    (polyTime_comp (polyTime_comp hunpack hstep) hpack)
    (polyTime_comp (polyTime_comp hlefts hinit) hpack)

end WhileCoding

open WhileCoding in
/-- A while loop is computable in polynomial time. Let `init` and `step` be computable in
polynomial time and `cont` a test on letters. Starting from `init w`, apply `step` as long as
the current word has a first letter that satisfies `cont`. If this takes `rounds w`
applications, where `rounds w` and the lengths of all the words met are at most `q(|w|)` for
a polynomial `q`, then the function `w ↦ step^[rounds w] (init w)` is computable in polynomial
time.

The number `rounds w` has to be the exact number of applications for every word `w`. For a
loop that stops on the test or after `|ctr w|` rounds, whichever comes first, iterate the
guarded step `fun x => if [headIs cont x] = [true] then step x else x` with
`polyTime_iterate_from`; this step is computable in polynomial time by `polyTime_cond` and
`polyTime_headTest`. -/
theorem polyTime_while {Γ Δ : Type} {step : List Δ → List Δ} (hstep : PolyTime step)
    (cont : Δ → Bool) {init : List Γ → List Δ} (hinit : PolyTime init) {rounds : List Γ → ℕ}
    {q : Polynomial ℕ}
    (hcont : ∀ w i, i < rounds w → headIs cont (step^[i] (init w)) = true)
    (hstop : ∀ w, headIs cont (step^[rounds w] (init w)) = false)
    (hrounds : ∀ w, rounds w ≤ q.eval w.length)
    (hlen : ∀ w i, i ≤ rounds w → (step^[i] (init w)).length ≤ q.eval w.length) :
    PolyTime (fun w => step^[rounds w] (init w)) := by
  have := finite_of_polyTime hstep
  have := Fintype.ofFinite Δ
  have := finite_of_polyTime hinit
  have := Fintype.ofFinite Γ
  have hraw := polyTime_doWhile_reverse (polyTime_round hinit hstep) (Sum.inl : Γ → Γ ⊕ Option Δ)
    (packedTest cont) (rounds := rounds) (q := X + q + 1)
    (fun w i hi => by rw [iterate_round, headIs_pack]; exact hcont w i hi)
    (fun w => by rw [iterate_round, headIs_pack]; exact hstop w)
    (fun w => by
      have := hrounds w
      simp only [eval_add, eval_X, eval_one]
      omega)
    (fun w i hi => by
      simp only [eval_add, eval_X, eval_one]
      cases i with
      | zero => simp; omega
      | succ i =>
          have := hlen w i (by omega)
          rw [iterate_round, length_pack]
          omega)
  have hunpack : PolyTime (unpack : List (Γ ⊕ Option Δ) → List Δ) := polyTime_filterMap _
  refine polyTime_of_eq (polyTime_comp (polyTime_comp hraw polyTime_reverse) hunpack) fun w => ?_
  simp [iterate_round]

/-! ### Folding over a counter word -/

namespace FoldCoding

variable {Θ Δ : Type}

/-- A counter word and an accumulator in one word: the counter in letters of the first kind,
then the accumulator in letters of the second kind. -/
def tagged (c : List Θ) (x : List Δ) : List (Θ ⊕ Δ) :=
  c.map Sum.inl ++ x.map Sum.inr

/-- The step chosen by the first letter of the counter, if there is one. -/
def applyHead (step : Θ → List Δ → List Δ) : Option Θ → List Δ → List Δ
  | none, x => x
  | some a, x => step a x

/-- One round of a fold: remove the first letter of the counter and apply its step to the
accumulator. -/
def round (step : Θ → List Δ → List Δ) (u : List (Θ ⊕ Δ)) : List (Θ ⊕ Δ) :=
  tagged (lefts u).tail (applyHead step (lefts u).head? (rights u))

/-- The counter of a tagged word. -/
@[simp] theorem lefts_tagged (c : List Θ) (x : List Δ) : lefts (tagged c x) = c := by
  simp [tagged]

/-- The accumulator of a tagged word. -/
@[simp] theorem rights_tagged (c : List Θ) (x : List Δ) : rights (tagged c x) = x := by
  simp [tagged]

/-- The length of a tagged word. -/
@[simp] theorem length_tagged (c : List Θ) (x : List Δ) :
    (tagged c x).length = c.length + x.length := by
  simp [tagged]

/-- A tagged word starts with a letter of the first kind exactly if the counter is not
empty. -/
theorem headIs_tagged (c : List Θ) (x : List Δ) :
    headIs Sum.isLeft (tagged c x) = !c.isEmpty := by
  cases c with
  | nil => cases x <;> rfl
  | cons a c => rfl

/-- After `k` rounds, the first `k` letters of the counter are folded into the
accumulator. -/
theorem iterate_round (step : Θ → List Δ → List Δ) (k : ℕ) (c : List Θ) (x : List Δ) :
    (round step)^[k] (tagged c x) =
      tagged (c.drop k) ((c.take k).foldl (fun acc a => step a acc) x) := by
  induction k generalizing c x with
  | zero => simp
  | succ k ih =>
      rw [Function.iterate_succ_apply]
      cases c with
      | nil => simpa [round, applyHead] using ih [] x
      | cons a c => simpa [round, applyHead] using ih c (step a x)

/-- A round is computable in polynomial time if every step is. -/
theorem polyTime_round [Fintype Θ] [Fintype Δ] {step : Θ → List Δ → List Δ}
    (hstep : ∀ a, PolyTime (step a)) : PolyTime (round step) := by
  classical
  have hlefts : PolyTime (lefts : List (Θ ⊕ Δ) → List Θ) := polyTime_filterMap _
  have hrights : PolyTime (rights : List (Θ ⊕ Δ) → List Δ) := polyTime_filterMap _
  have hctr : PolyTime (fun u : List (Θ ⊕ Δ) => (lefts u).tail) :=
    polyTime_comp hlefts polyTime_tail
  have hacc : PolyTime (fun u : List (Θ ⊕ Δ) => applyHead step (lefts u).head? (rights u)) := by
    refine polyTime_cases (fun u : List (Θ ⊕ Δ) => (lefts u).head?)
      (fun o => (polyTime_comp hlefts (polyTime_headTest fun h => decide (h = o)) :))
      (fun o u => applyHead step o (rights u)) fun o => ?_
    cases o with
    | none => exact hrights
    | some a => exact polyTime_comp hrights (hstep a)
  exact polyTime_tagged hctr hacc

end FoldCoding

open FoldCoding in
/-- A fold over a counter word is computable in polynomial time. Let `step a` be computable in
polynomial time for every letter `a` of a finite alphabet, and let `ctr` and `init` be
computable in polynomial time. Starting from the accumulator `init w`, apply `step a` for the
letters `a` of `ctr w` in turn. If the accumulators met on the way have length at most
`q(|w|)` for a polynomial `q`, then the function writing the last accumulator is computable
in polynomial time. -/
theorem polyTime_foldl {Γ Θ Δ : Type} [Fintype Θ] [Fintype Δ] {step : Θ → List Δ → List Δ}
    (hstep : ∀ a, PolyTime (step a)) {ctr : List Γ → List Θ} (hctr : PolyTime ctr)
    {init : List Γ → List Δ} (hinit : PolyTime init) {q : Polynomial ℕ}
    (hlen : ∀ w k, k ≤ (ctr w).length →
      (((ctr w).take k).foldl (fun acc a => step a acc) (init w)).length ≤ q.eval w.length) :
    PolyTime (fun w => (ctr w).foldl (fun acc a => step a acc) (init w)) := by
  obtain ⟨pc, hpc⟩ := polyTime_length_le hctr
  have hstart : PolyTime (fun w => tagged (ctr w) (init w)) := polyTime_tagged hctr hinit
  have hloop := polyTime_while (polyTime_round hstep) Sum.isLeft hstart
    (rounds := fun w => (ctr w).length) (q := pc + q)
    (fun w i hi => by
      rw [iterate_round, headIs_tagged]
      cases h : (ctr w).drop i with
      | nil => rw [List.drop_eq_nil_iff] at h; omega
      | cons a c => rfl)
    (fun w => by simp [iterate_round, headIs_tagged])
    (fun w => by
      have := hpc w
      simp only [eval_add]
      omega)
    (fun w i hi => by
      have h₁ := hpc w
      have h₂ := hlen w i hi
      simp only [iterate_round, length_tagged, List.length_drop, eval_add]
      omega)
  have hrights : PolyTime (rights : List (Θ ⊕ Δ) → List Δ) := polyTime_filterMap _
  refine polyTime_of_eq (polyTime_comp hloop hrights) fun w => ?_
  simp [iterate_round]

/-- The steps of a fold may be given by one function on words with a leading letter: if the
function that applies to the letters of the second kind the step chosen by the first letter of
the first kind is computable in polynomial time, then so is every single step. Hence the
hypothesis of `polyTime_foldl` on the steps is the same as polynomial-time computability of
the step as a function of the letter and of the accumulator. -/
theorem polyTime_step_of_tagged {Θ Δ : Type} [Fintype Θ] [Fintype Δ]
    {step : Θ → List Δ → List Δ}
    (h : PolyTime (fun u : List (Θ ⊕ Δ) =>
      FoldCoding.applyHead step (lefts u).head? (rights u))) (a : Θ) : PolyTime (step a) :=
  polyTime_of_eq (polyTime_comp (polyTime_cons (Sum.inl a : Θ ⊕ Δ) (polyTime_map Sum.inr)) h)
    fun x => by simp [FoldCoding.applyHead]

/-- Folding a step that keeps the letters of the first kind of the accumulator, a parameter
word, and applies a function of the parameter and of the letters of the second kind. -/
theorem foldl_param_tagged {Θ Ξ Δ : Type} (step : Θ → List Ξ → List Δ → List Δ) (l : List Θ)
    (p : List Ξ) (x : List Δ) :
    l.foldl (fun (acc : List (Ξ ⊕ Δ)) a =>
        (lefts acc).map Sum.inl ++ (step a (lefts acc) (rights acc)).map Sum.inr)
      (p.map Sum.inl ++ x.map Sum.inr) =
      p.map Sum.inl ++ (l.foldl (fun acc a => step a p acc) x).map Sum.inr := by
  induction l generalizing x with
  | nil => rfl
  | cons a l ih => simpa using ih (step a p x)

/-- A fold with a parameter is computable in polynomial time. Let every step be a function of
a parameter word and of the accumulator, computable in polynomial time as a function of the
two words written in letters of two kinds, and let `ctr`, `param` and `init` be computable in
polynomial time. Starting from the accumulator `init w`, apply the step of the letters of
`ctr w` in turn, each time with the parameter `param w`. If the accumulators met on the way
have length at most `q(|w|)` for a polynomial `q`, then the function writing the last
accumulator is computable in polynomial time. -/
theorem polyTime_foldl_param {Γ Θ Ξ Δ : Type} [Fintype Θ] [Fintype Ξ] [Fintype Δ]
    {step : Θ → List Ξ → List Δ → List Δ}
    (hstep : ∀ a, PolyTime (fun u : List (Ξ ⊕ Δ) => step a (lefts u) (rights u)))
    {ctr : List Γ → List Θ} (hctr : PolyTime ctr) {param : List Γ → List Ξ}
    (hparam : PolyTime param) {init : List Γ → List Δ} (hinit : PolyTime init)
    {q : Polynomial ℕ}
    (hlen : ∀ w k, k ≤ (ctr w).length →
      (((ctr w).take k).foldl (fun acc a => step a (param w) acc) (init w)).length ≤
        q.eval w.length) :
    PolyTime (fun w => (ctr w).foldl (fun acc a => step a (param w) acc) (init w)) := by
  obtain ⟨pp, hpp⟩ := polyTime_length_le hparam
  have hlefts : PolyTime (lefts : List (Ξ ⊕ Δ) → List Ξ) := polyTime_filterMap _
  have hrights : PolyTime (rights : List (Ξ ⊕ Δ) → List Δ) := polyTime_filterMap _
  have hfold := polyTime_foldl (Θ := Θ) (Δ := Ξ ⊕ Δ)
    (step := fun a u => (lefts u).map Sum.inl ++ (step a (lefts u) (rights u)).map Sum.inr)
    (fun a => polyTime_tagged hlefts (hstep a)) hctr (polyTime_tagged hparam hinit)
    (q := pp + q) (fun w k hk => by
      have h₁ := hpp w
      have h₂ := hlen w k hk
      simp only [foldl_param_tagged, List.length_append, List.length_map, eval_add]
      omega)
  refine polyTime_of_eq (polyTime_comp hfold hrights) fun w => ?_
  simp [foldl_param_tagged]

/-- Folding a step that ignores the letters is iterating it. -/
theorem foldl_const_eq_iterate {Θ α : Type} (f : α → α) (l : List Θ) (x : α) :
    l.foldl (fun acc _ => f acc) x = f^[l.length] x := by
  induction l generalizing x with
  | nil => rfl
  | cons a l ih => simpa using ih (f x)

/-- A bound on the lengths of the accumulators of a fold: if every step makes a word at most
`c` letters longer, then folding over a word `l` makes the accumulator at most `|l| * c`
letters longer. -/
theorem length_foldl_le_add_mul {Θ Δ : Type} {step : Θ → List Δ → List Δ} {c : ℕ}
    (hstep : ∀ a x, (step a x).length ≤ x.length + c) (l : List Θ) (x : List Δ) :
    (l.foldl (fun acc a => step a acc) x).length ≤ x.length + l.length * c := by
  induction l generalizing x with
  | nil => simp
  | cons a l ih =>
      have h := ih (step a x)
      have h' := hstep a x
      rw [List.foldl_cons, List.length_cons, Nat.succ_mul]
      omega

/-- Bounded iteration is computable in polynomial time. Let `step`, `ctr` and `init` be
computable in polynomial time. If the iterates `step^[i] (init w)` for `i` up to the length of
`ctr w` have length at most `q(|w|)` for a polynomial `q`, then the function applying `step`
to `init w` as often as `ctr w` is long is computable in polynomial time. -/
theorem polyTime_iterate_from {Γ Θ Δ : Type} [Fintype Θ] {step : List Δ → List Δ}
    (hstep : PolyTime step) {ctr : List Γ → List Θ} (hctr : PolyTime ctr)
    {init : List Γ → List Δ} (hinit : PolyTime init) {q : Polynomial ℕ}
    (hlen : ∀ w i, i ≤ (ctr w).length → (step^[i] (init w)).length ≤ q.eval w.length) :
    PolyTime (fun w => step^[(ctr w).length] (init w)) := by
  have := finite_of_polyTime hstep
  have := Fintype.ofFinite Δ
  refine polyTime_of_eq (polyTime_foldl (step := fun _ : Θ => step) (fun _ => hstep) hctr hinit
    (q := q) fun w k hk => ?_) fun w => foldl_const_eq_iterate step _ _
  have h := hlen w k hk
  rw [foldl_const_eq_iterate, List.length_take, Nat.min_eq_left hk]
  exact h

/-- Bounded iteration, in its simplest form. Let `step` be computable in polynomial time, and
let the number `count w`, written in unary, be computable in polynomial time. If the iterates
`step^[i] w` for `i ≤ count w` have length at most `q(|w|)` for a polynomial `q`, then
`w ↦ step^[count w] w` is computable in polynomial time. Without the bound on the lengths
this fails: repeated doubling gives words of exponential length.

For `count w = |w|` the hypothesis `hunary` is `polyTime_length_unary ()`, and for
`count w = p(|w|)` with a polynomial `p` it is `polyTime_replicate_eval_unit p` of
`Lax238815Proofs.PolyTimeIteration.Padding`. -/
theorem polyTime_iterate {Γ : Type} {step : List Γ → List Γ} (hstep : PolyTime step)
    {count : List Γ → ℕ} (hunary : PolyTime (fun w => List.replicate (count w) ()))
    {q : Polynomial ℕ} (hbound : ∀ w i, i ≤ count w → (step^[i] w).length ≤ q.eval w.length) :
    PolyTime (fun w => step^[count w] w) := by
  have := finite_of_polyTime hstep
  have := Fintype.ofFinite Γ
  exact polyTime_of_eq (polyTime_iterate_from hstep hunary polyTime_id (q := q)
    fun w i hi => hbound w i (by simpa using hi)) fun w => by simp

/-! ### Reading a word with a state that is a word -/

/-- The pair of the state and the output after reading the letters of `l` from the state `s`
with the output `o` so far: at every letter `a`, the word `emit a s` is written and the state
becomes `update a s`. -/
def mapAccum {Θ Ξ Δ : Type} (update : Θ → List Ξ → List Ξ) (emit : Θ → List Ξ → List Δ)
    (l : List Θ) (s : List Ξ) (o : List Δ) : List Ξ × List Δ :=
  l.foldl (fun p a => (update a p.1, p.2 ++ emit a p.1)) (s, o)

namespace MapAccum

variable {Θ Ξ Δ : Type} (update : Θ → List Ξ → List Ξ) (emit : Θ → List Ξ → List Δ)

/-- Reading no letter changes nothing. -/
@[simp] theorem mapAccum_nil (s : List Ξ) (o : List Δ) : mapAccum update emit [] s o = (s, o) :=
  rfl

/-- Reading a first letter `a` writes `emit a s` and continues from `update a s`. -/
@[simp] theorem mapAccum_cons (a : Θ) (l : List Θ) (s : List Ξ) (o : List Δ) :
    mapAccum update emit (a :: l) s o = mapAccum update emit l (update a s) (o ++ emit a s) :=
  rfl

/-- Reading a concatenation `l₁ ++ l₂` is reading `l₁` and then reading `l₂` from the state and
the output reached after `l₁`. -/
theorem mapAccum_append (l₁ l₂ : List Θ) (s : List Ξ) (o : List Δ) :
    mapAccum update emit (l₁ ++ l₂) s o =
      mapAccum update emit l₂ (mapAccum update emit l₁ s o).1 (mapAccum update emit l₁ s o).2 := by
  simp only [mapAccum, List.foldl_append]

/-- The state after reading a word is the fold of the updates. -/
theorem mapAccum_fst (l : List Θ) (s : List Ξ) (o : List Δ) :
    (mapAccum update emit l s o).1 = l.foldl (fun s a => update a s) s := by
  induction l generalizing s o with
  | nil => rfl
  | cons a l ih => simpa using ih (update a s) (o ++ emit a s)

/-- The output so far stays in front of what is written. -/
theorem mapAccum_snd (l : List Θ) (s : List Ξ) (o : List Δ) :
    (mapAccum update emit l s o).2 = o ++ (mapAccum update emit l s []).2 := by
  induction l generalizing s o with
  | nil => simp
  | cons a l ih =>
      rw [mapAccum_cons, ih, mapAccum_cons, ih (update a s) ([] ++ emit a s)]
      simp

/-- If all states met have length at most `Q`, and on such states every written word has
length at most `E`, then the output grows by at most `E` at every letter. -/
theorem length_mapAccum_snd_le {Q E : ℕ} (hE : ∀ a s, s.length ≤ Q → (emit a s).length ≤ E)
    (l : List Θ) (s : List Ξ) (o : List Δ)
    (hQ : ∀ k ≤ l.length, ((l.take k).foldl (fun s a => update a s) s).length ≤ Q) :
    (mapAccum update emit l s o).2.length ≤ o.length + l.length * E := by
  induction l generalizing s o with
  | nil => simp
  | cons a l ih =>
      have h₀ := hE a s (by simpa using hQ 0 (by simp))
      have h := ih (update a s) (o ++ emit a s) fun k hk => by
        simpa using hQ (k + 1) (by simpa using hk)
      rw [mapAccum_cons]
      rw [List.length_append] at h
      rw [List.length_cons, Nat.succ_mul]
      omega

/-- Folding the step that keeps the state in letters of the first kind and the output in
letters of the second kind is reading the word with state and output. -/
theorem foldl_tagged (l : List Θ) (s : List Ξ) (o : List Δ) :
    l.foldl (fun (acc : List (Ξ ⊕ Δ)) a =>
        (update a (lefts acc)).map Sum.inl ++
          (rights acc ++ emit a (lefts acc)).map Sum.inr)
      (s.map Sum.inl ++ o.map Sum.inr) =
      (mapAccum update emit l s o).1.map Sum.inl ++
        (mapAccum update emit l s o).2.map Sum.inr := by
  induction l generalizing s o with
  | nil => rfl
  | cons a l ih => simpa using ih (update a s) (o ++ emit a s)

end MapAccum

open MapAccum in
/-- Reading a word with a state that is itself a word is computable in polynomial time. Let
`update a` and `emit a` be computable in polynomial time for every letter `a` of a finite
alphabet, and let `ctr` and `init` be computable in polynomial time. Read `ctr w` letter by
letter from the state `init w`; at a letter `a` in a state `s`, write `emit a s` and pass to
the state `update a s`. If the states met have length at most `q(|w|)` for a polynomial `q`,
then the function writing the state after the last letter in letters of the first kind,
followed by all that was written in letters of the second kind, is computable in polynomial
time. -/
theorem polyTime_mapAccum_tagged {Γ Θ Ξ Δ : Type} [Fintype Θ] [Fintype Ξ] [Fintype Δ]
    {update : Θ → List Ξ → List Ξ} (hupdate : ∀ a, PolyTime (update a))
    {emit : Θ → List Ξ → List Δ} (hemit : ∀ a, PolyTime (emit a))
    {ctr : List Γ → List Θ} (hctr : PolyTime ctr) {init : List Γ → List Ξ}
    (hinit : PolyTime init) {q : Polynomial ℕ}
    (hlen : ∀ w k, k ≤ (ctr w).length →
      (((ctr w).take k).foldl (fun s a => update a s) (init w)).length ≤ q.eval w.length) :
    PolyTime (fun w => (mapAccum update emit (ctr w) (init w) []).1.map Sum.inl ++
      ((mapAccum update emit (ctr w) (init w) []).2.map Sum.inr : List (Ξ ⊕ Δ))) := by
  have := finite_of_polyTime hctr
  have := Fintype.ofFinite Γ
  obtain ⟨pc, hpc⟩ := polyTime_length_le hctr
  choose pe hpe using fun a => polyTime_length_le (hemit a)
  let pE : Polynomial ℕ := ∑ a, pe a
  have hE : ∀ (w : List Γ) a s, s.length ≤ q.eval w.length →
      (emit a s).length ≤ (pE.comp q).eval w.length := by
    intro w a s hs
    refine (hpe a s).trans ((Lax434930Proofs.PolynomialComposition.eval_mono (pe a) hs).trans ?_)
    rw [eval_comp, eval_finsetSum]
    exact Finset.single_le_sum (f := fun a => (pe a).eval (q.eval w.length))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
  have hlefts : PolyTime (lefts : List (Ξ ⊕ Δ) → List Ξ) := polyTime_filterMap _
  have hrights : PolyTime (rights : List (Ξ ⊕ Δ) → List Δ) := polyTime_filterMap _
  have hfold := polyTime_foldl (Θ := Θ) (Δ := Ξ ⊕ Δ)
    (step := fun a u => (update a (lefts u)).map Sum.inl ++
      (rights u ++ emit a (lefts u)).map Sum.inr)
    (fun a => polyTime_tagged (polyTime_comp hlefts (hupdate a))
      (polyTime_append hrights (polyTime_comp hlefts (hemit a))))
    hctr (polyTime_tagged hinit (polyTime_const (Γ := Γ) ([] : List Δ)))
    (q := q + pc * pE.comp q) (fun (w : List Γ) k hk => by
      have h₁ := hlen w k hk
      have h₂ := length_mapAccum_snd_le update emit (hE w) ((ctr w).take k) (init w) []
        fun j hj => by
          have hj' : j ≤ k := by
            rw [List.length_take] at hj
            omega
          rw [List.take_take, Nat.min_eq_left hj']
          exact hlen w j (by omega)
      have h₃ : ((ctr w).take k).length * (pE.comp q).eval w.length ≤
          pc.eval w.length * (pE.comp q).eval w.length := by
        refine Nat.mul_le_mul_right _ ?_
        rw [List.length_take]
        exact (Nat.min_le_right _ _).trans (hpc w)
      rw [foldl_tagged, List.length_append, List.length_map, List.length_map,
        mapAccum_fst, eval_add, eval_mul]
      simp only [List.length_nil, Nat.zero_add] at h₂
      omega)
  refine polyTime_of_eq hfold fun w => ?_
  have h := foldl_tagged update emit (ctr w) (init w) []
  simpa using h

/-- Reading a word with a state that is itself a word: under the hypotheses of
`polyTime_mapAccum_tagged`, the function writing all the words written on the way is
computable in polynomial time. -/
theorem polyTime_mapAccum {Γ Θ Ξ Δ : Type} [Fintype Θ] [Fintype Ξ] [Fintype Δ]
    {update : Θ → List Ξ → List Ξ} (hupdate : ∀ a, PolyTime (update a))
    {emit : Θ → List Ξ → List Δ} (hemit : ∀ a, PolyTime (emit a))
    {ctr : List Γ → List Θ} (hctr : PolyTime ctr) {init : List Γ → List Ξ}
    (hinit : PolyTime init) {q : Polynomial ℕ}
    (hlen : ∀ w k, k ≤ (ctr w).length →
      (((ctr w).take k).foldl (fun s a => update a s) (init w)).length ≤ q.eval w.length) :
    PolyTime (fun w => (mapAccum update emit (ctr w) (init w) []).2) := by
  have hrights : PolyTime (rights : List (Ξ ⊕ Δ) → List Δ) := polyTime_filterMap _
  refine polyTime_of_eq
    (polyTime_comp (polyTime_mapAccum_tagged hupdate hemit hctr hinit hlen) hrights) fun w => ?_
  simp

/-- With a state that never changes, what is written on a word is the concatenation of the
words written at its letters. -/
theorem mapAccum_id_snd {Θ Ξ Δ : Type} (emit : Θ → List Ξ → List Δ) (l : List Θ) (s : List Ξ)
    (o : List Δ) :
    (mapAccum (fun _ s => s) emit l s o).2 = o ++ l.flatMap (fun a => emit a s) := by
  induction l generalizing o with
  | nil => simp [mapAccum]
  | cons a l ih => rw [MapAccum.mapAccum_cons, ih]; simp

/-- Replacing every letter of a word by a word computed from a parameter is computable in
polynomial time: if `h a` is computable in polynomial time for every letter `a` of a finite
alphabet, and `ctr` and `param` are computable in polynomial time, then so is the function
that replaces every letter `a` of `ctr w` by `h a (param w)`. Its values may be longer than
linear in the input. -/
theorem polyTime_flatMap_of_polyTime {Γ Θ Ξ Δ : Type} [Fintype Θ] [Fintype Ξ] [Fintype Δ]
    {h : Θ → List Ξ → List Δ} (hh : ∀ a, PolyTime (h a)) {ctr : List Γ → List Θ}
    (hctr : PolyTime ctr) {param : List Γ → List Ξ} (hparam : PolyTime param) :
    PolyTime (fun w => (ctr w).flatMap (fun a => h a (param w))) := by
  obtain ⟨pp, hpp⟩ := polyTime_length_le hparam
  refine polyTime_of_eq (polyTime_mapAccum (update := fun _ s => s) (fun _ => polyTime_id) hh
    hctr hparam (q := pp) fun w k _ => ?_) fun w => ?_
  · have hconst : ∀ (l : List Θ) (s : List Ξ), l.foldl (fun s _ => s) s = s := by
      intro l
      induction l with
      | nil => exact fun _ => rfl
      | cons a l ih => exact fun s => ih s
    rw [hconst]
    exact hpp w
  · rw [mapAccum_id_snd, List.nil_append]

end Lax238815Proofs.PolyTimeIteration
