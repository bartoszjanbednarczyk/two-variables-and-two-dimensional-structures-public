import Lax238815Proofs.PolyTimeIteration

/-!
# Writing a block for every position of a word

General facts about functions on words computable in polynomial time; none of them is
specific to tilings. A word of `i` letters stands for the number `i` written in unary.

* `mapAccum_snd_zipIdx` describes the output of a `mapAccum` whose update does not depend on
  the letter read: at the letter `a` at the position `i`, it writes `emit a` of the state
  after `i` updates.
* `polyTime_flatMap_zipIdx`: let `u` be a function into the words over a finite alphabet and,
  for every letter `a` of this alphabet, `h a` a function on unary words with values over a
  finite alphabet, all computable in polynomial time. Then so is the function that writes,
  for every letter `a` of the word `u w`, at the position `i`, the value of `h a` at the word
  of `i` letters. `polyTime_flatMap_range` is the case of a single function `g` in place of
  the functions `h a`: write the value of `g` at the word of `i` letters, for all `i` below
  the length of `u w`.
* `incr` is the successor on binary words of a fixed length, least significant digit first.
  It is computable in polynomial time (`polyTime_incr`); started on the word of `m` zeros,
  after `i` steps it has reached the word `digits m i` of the `m` lowest binary digits of
  `i` (`iterate_incr`).
-/

namespace Lax238815Proofs.Tiling

open Lax238815.PolynomialTime
open Lax238815Proofs.PolyTimeBasics Lax238815Proofs.PolyTimeClosure
open Lax238815Proofs.PolyTimeIteration Lax238815Proofs.PolyTimeIteration.MapAccum

variable {Γ Θ Ξ Δ : Type}

/-- The output of a `mapAccum` whose update `upd` ignores the letter, started in the state
reached from `s` after `n` updates, with the output `o` so far: it appends to `o`, at the
letter `a` with the index `i` (counted from `n`), `emit a` of the state reached from `s`
after `i` updates. -/
theorem mapAccum_snd_zipIdx_from (upd : List Ξ → List Ξ) (emit : Θ → List Ξ → List Δ)
    (l : List Θ) (s : List Ξ) (n : ℕ) (o : List Δ) :
    (mapAccum (fun _ s => upd s) emit l (upd^[n] s) o).2 =
      o ++ (l.zipIdx n).flatMap (fun p => emit p.1 (upd^[p.2] s)) := by
  induction l generalizing n o with
  | nil => simp
  | cons a l ih =>
    rw [mapAccum_cons, ← Function.iterate_succ_apply' upd n s, ih (n + 1)]
    simp

/-- The output of a `mapAccum` whose update `upd` ignores the letter, started in the state
`s` with the empty output: at the letter `a` at the position `i` it writes
`emit a (upd^[i] s)`. -/
theorem mapAccum_snd_zipIdx (upd : List Ξ → List Ξ) (emit : Θ → List Ξ → List Δ)
    (l : List Θ) (s : List Ξ) :
    (mapAccum (fun _ s => upd s) emit l s []).2 =
      l.zipIdx.flatMap (fun p => emit p.1 (upd^[p.2] s)) := by
  simpa using mapAccum_snd_zipIdx_from upd emit l s 0 []

/-- Adding one letter `i` times to the empty word gives the word of `i` letters. -/
theorem iterate_cons_unit (i : ℕ) :
    (fun s : List Unit => () :: s)^[i] [] = List.replicate i () := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply', ih, List.replicate_succ]

/-- For every letter `a` of the word `u w`, at the position `i`, write the value of `h a` at
the word of `i` letters: this is computable in polynomial time if `u` and every `h a` are,
where the alphabets of the values of `u` and of the functions `h a` are finite. -/
theorem polyTime_flatMap_zipIdx [Fintype Θ] [Fintype Δ] {h : Θ → List Unit → List Δ}
    (hh : ∀ a, PolyTime (h a)) {u : List Γ → List Θ} (hu : PolyTime u) :
    PolyTime (fun w => (u w).zipIdx.flatMap (fun p => h p.1 (List.replicate p.2 ()))) := by
  have := finite_of_polyTime hu
  have := Fintype.ofFinite Γ
  obtain ⟨p, hp⟩ := polyTime_length_le hu
  refine polyTime_of_eq (polyTime_mapAccum (update := fun _ s => () :: s) (emit := h)
    (fun _ => polyTime_cons () polyTime_id) hh hu (polyTime_const []) (q := p) ?_) fun w => ?_
  · intro w k _
    refine le_trans ?_ (hp w)
    rw [foldl_const_eq_iterate (fun s : List Unit => () :: s), iterate_cons_unit]
    simp
  · rw [mapAccum_snd_zipIdx (fun s : List Unit => () :: s)]
    simp only [iterate_cons_unit]

/-- For every `i` below the length of the word `u w`, write the value of `g` at the word of
`i` letters: this is computable in polynomial time if `u` and `g` are, where the alphabets of
the values of `u` and of `g` are finite. -/
theorem polyTime_flatMap_range [Fintype Θ] [Fintype Δ] {g : List Unit → List Δ}
    (hg : PolyTime g) {u : List Γ → List Θ} (hu : PolyTime u) :
    PolyTime (fun w => (List.range (u w).length).flatMap (fun i => g (List.replicate i ()))) := by
  refine polyTime_of_eq (polyTime_flatMap_zipIdx (h := fun _ => g) (fun _ => hg) hu) fun w => ?_
  rw [List.range_eq_range', ← List.zipIdx_map_snd 0 (u w), List.flatMap_map]

/-! ### A binary counter of fixed length -/

/-- The successor on binary words of a fixed length, least significant digit first; the word
of ones is followed by the word of zeros. -/
def incr : List Bool → List Bool
  | [] => []
  | false :: x => true :: x
  | true :: x => false :: incr x

/-- The successor on binary words of a fixed length is computable in polynomial time. -/
theorem polyTime_incr : PolyTime incr := by
  refine polyTime_of_eq (polyTime_transduce (σ := Bool) (fun c b => c && b)
    (fun c b => [c != b]) (fun _ => []) true) fun x => ?_
  have hid : ∀ x : List Bool, transduce (σ := Bool) (fun c b => c && b)
      (fun c b => [c != b]) (fun _ => []) false x = x := by
    intro x
    rw [transduce_of_absorbing _ _ _ _ (fun _ => rfl)]
    simp
  induction x with
  | nil => rfl
  | cons b x ih => cases b <;> simp [incr, hid, ih]

/-- The `m` lowest binary digits of `n`, the least significant one first. -/
def digits (m n : ℕ) : List Bool := (List.range m).map n.testBit

/-- There are `m` digits. -/
@[simp] theorem length_digits (m n : ℕ) : (digits m n).length = m := by
  simp [digits]

/-- The `m + 1` lowest digits of `n` are its lowest digit followed by the `m` lowest digits of
`n / 2`. -/
theorem digits_succ (m n : ℕ) : digits (m + 1) n = n.testBit 0 :: digits m (n / 2) := by
  simp [digits, List.range_succ_eq_map, Nat.testBit_succ, Function.comp_def]

/-- The `m` lowest digits of `0` are `m` zeros. -/
theorem digits_zero (m : ℕ) : digits m 0 = List.replicate m false := by
  simp [digits, List.eq_replicate_iff]

/-- The successor on the `m` lowest digits of `n` gives those of `n + 1`. -/
theorem incr_digits (m n : ℕ) : incr (digits m n) = digits m (n + 1) := by
  induction m generalizing n with
  | zero => rfl
  | succ m ih =>
    rw [digits_succ, digits_succ]
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · have h1 : (n + 1) / 2 = n / 2 := by omega
      simp [Nat.testBit_zero, h, incr, h1]
      omega
    · have h1 : (n + 1) / 2 = n / 2 + 1 := by omega
      simp [Nat.testBit_zero, h, incr, h1, ih]
      omega

/-- After `i` steps from the word of `m` zeros, the counter shows the `m` lowest digits of
`i`. -/
theorem iterate_incr (m i : ℕ) : incr^[i] (List.replicate m false) = digits m i := by
  induction i with
  | zero => rw [Function.iterate_zero, id, digits_zero]
  | succ i ih => rw [Function.iterate_succ_apply', ih, incr_digits]

/-- The `m` lowest digits of `n`, each paired with its position. -/
theorem zipIdx_digits (m n : ℕ) :
    (digits m n).zipIdx = (List.range m).map (fun b => (n.testBit b, b)) := by
  apply List.ext_getElem <;> simp [digits]

end Lax238815Proofs.Tiling
