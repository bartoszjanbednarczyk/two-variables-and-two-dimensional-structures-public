import Lax238815Proofs.PolyTimeIteration.Padding

/-!
# Reading two words side by side

The *padded zip* of two words (`zipPad`) lists the pairs of letters at equal positions, with
a missing letter where one word is longer than the other. If two functions are computable in
polynomial time, then so is the padded zip of their values (`polyTime_zipPad`); the machine
reads the first value letter by letter and keeps the rest of the second value as its state.

Everything that reads two words in step follows by a letter-to-letter map, a filter or a
sequential transducer on the padded zip: `List.zipWith` (`polyTime_zipWith`), prefixes and
suffixes of a computed length (`polyTime_take_length`, `polyTime_drop_length`), and the tests
for equality, for being a prefix and for comparing lengths (`polyTime_decide_eq`,
`polyTime_decide_prefix`, `polyTime_decide_length_le`), also as functions of two binary words
(`polyTime₂_decide_eq` and the like).
-/

namespace Lax238815Proofs.PolyTimeIteration

open Polynomial
open Lax238815.PolynomialTime Lax434930.PolynomialTime
open Lax238815Proofs.PolyTimeBasics Lax238815Proofs.PolyTimeClosure

variable {Γ α β Ω : Type}

/-- The padded zip of two words: the pairs of letters at equal positions, where a missing
letter stands for a position beyond the end of the shorter word. -/
def zipPad : List α → List β → List (Option α × Option β)
  | [], ys => ys.map (fun b => (none, some b))
  | a :: xs, [] => (some a, none) :: zipPad xs []
  | a :: xs, b :: ys => (some a, some b) :: zipPad xs ys

/-- The padded zip with an empty first word. -/
@[simp] theorem zipPad_nil (ys : List β) :
    zipPad ([] : List α) ys = ys.map (fun b => (none, some b)) := by
  cases ys <;> rfl

/-- The padded zip with a non-empty first word and an empty second word. -/
@[simp] theorem zipPad_cons_nil (a : α) (xs : List α) :
    zipPad (a :: xs) ([] : List β) = (some a, none) :: zipPad xs [] :=
  rfl

/-- The padded zip of two non-empty words. -/
@[simp] theorem zipPad_cons_cons (a : α) (xs : List α) (b : β) (ys : List β) :
    zipPad (a :: xs) (b :: ys) = (some a, some b) :: zipPad xs ys :=
  rfl

/-- The padded zip with a non-empty first word, whatever the second word. -/
theorem zipPad_cons (a : α) (xs : List α) (ys : List β) :
    zipPad (a :: xs) ys = (some a, ys.head?) :: zipPad xs ys.tail := by
  cases ys <;> rfl

/-- The length of the padded zip is the length of the longer word. -/
theorem length_zipPad (xs : List α) (ys : List β) :
    (zipPad xs ys).length = max xs.length ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih => cases ys <;> simp [ih]

/-- Reading the first word letter by letter with the rest of the second word as state writes
the padded zip, up to the letters of the second word that are left at the end. -/
theorem mapAccum_zipPad (xs : List α) (ys : List β) (o : List (Option α × Option β)) :
    (mapAccum (fun _ s => s.tail) (fun a s => [(some a, s.head?)]) xs ys o).2 ++
      (mapAccum (fun _ s => s.tail) (fun a s => [(some a, s.head?)]) xs ys o).1.map
        (fun b => (none, some b)) = o ++ zipPad xs ys := by
  induction xs generalizing ys o with
  | nil => simp
  | cons a xs ih => rw [MapAccum.mapAccum_cons, ih, zipPad_cons]; simp

/-- Removing first letters does not make a word longer. -/
theorem length_foldl_tail_le {Θ : Type} (l : List Θ) (s : List β) :
    (l.foldl (fun s _ => s.tail) s).length ≤ s.length := by
  induction l generalizing s with
  | nil => exact le_rfl
  | cons a l ih => exact (ih s.tail).trans (by simp)

/-- The padded zip of the values of two functions computable in polynomial time is computable
in polynomial time. -/
theorem polyTime_zipPad [Fintype α] [Fintype β] {f : List Γ → List α} {g : List Γ → List β}
    (hf : PolyTime f) (hg : PolyTime g) : PolyTime (fun w => zipPad (f w) (g w)) := by
  obtain ⟨pg, hpg⟩ := polyTime_length_le hg
  have hacc := polyTime_mapAccum_tagged (Θ := α) (Ξ := β) (Δ := Option α × Option β)
    (update := fun _ s => s.tail) (fun _ => polyTime_tail)
    (emit := fun a s => [(some a, s.head?)]) (fun a => polyTime_ofHead fun o => [(some a, o)])
    hf hg (q := pg) fun w k _ => (length_foldl_tail_le _ _).trans (hpg w)
  have hout : PolyTime (fun u : List (β ⊕ (Option α × Option β)) =>
      rights u ++ (lefts u).map (fun b => ((none, some b) : Option α × Option β))) :=
    polyTime_append (polyTime_filterMap _)
      (polyTime_comp (polyTime_filterMap Sum.getLeft?) (polyTime_map _))
  refine polyTime_of_eq (polyTime_comp hacc hout) fun w => ?_
  have h := mapAccum_zipPad (f w) (g w) []
  simpa using h

/-! ### Letter-by-letter combination, prefixes and suffixes of a computed length -/

namespace PaddedZip

/-- The letter written by `List.zipWith` at a position of the padded zip. -/
def zipWithLetter (h : α → β → Ω) : Option α × Option β → Option Ω
  | (some a, some b) => some (h a b)
  | _ => none

end PaddedZip

open PaddedZip

/-- `List.zipWith` keeps the positions of the padded zip where both words have a letter. -/
theorem filterMap_zipPad (h : α → β → Ω) (xs : List α) (ys : List β) :
    (zipPad xs ys).filterMap (zipWithLetter h) = List.zipWith h xs ys := by
  induction xs generalizing ys with
  | nil => induction ys with
    | nil => rfl
    | cons b ys ih => simp [zipWithLetter]
  | cons a xs ih =>
      cases ys with
      | nil => simpa [zipWithLetter] using ih []
      | cons b ys => simp [zipWithLetter, ih]

/-- Combining the values of two functions computable in polynomial time letter by letter is
computable in polynomial time. -/
theorem polyTime_zipWith [Fintype α] [Fintype β] (h : α → β → Ω) {f : List Γ → List α}
    {g : List Γ → List β} (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime (fun w => List.zipWith h (f w) (g w)) :=
  polyTime_of_eq (polyTime_comp (polyTime_zipPad hf hg) (polyTime_filterMap (zipWithLetter h)))
    fun w => filterMap_zipPad h (f w) (g w)

/-- The word of pairs of letters at equal positions of the values of two functions computable
in polynomial time is computable in polynomial time. -/
theorem polyTime_zip [Fintype α] [Fintype β] {f : List Γ → List α} {g : List Γ → List β}
    (hf : PolyTime f) (hg : PolyTime g) : PolyTime (fun w => List.zip (f w) (g w)) :=
  polyTime_zipWith Prod.mk hf hg

/-- The letters of the first word at the positions of the padded zip where the second word
has a letter are the prefix of the first word of the length of the second. -/
theorem filterMap_zipPad_take (xs : List α) (ys : List β) :
    (zipPad xs ys).filterMap (fun p => if p.2.isSome then p.1 else none) =
      xs.take ys.length := by
  induction xs generalizing ys with
  | nil => induction ys with
    | nil => rfl
    | cons b ys ih => simp
  | cons a xs ih =>
      cases ys with
      | nil => simpa using ih []
      | cons b ys => simp [ih]

/-- The letters of the first word at the positions of the padded zip where the second word
has no letter are the first word without its prefix of the length of the second. -/
theorem filterMap_zipPad_drop (xs : List α) (ys : List β) :
    (zipPad xs ys).filterMap (fun p => if p.2.isSome then none else p.1) =
      xs.drop ys.length := by
  induction xs generalizing ys with
  | nil => induction ys with
    | nil => rfl
    | cons b ys ih => simp
  | cons a xs ih =>
      cases ys with
      | nil => simpa using ih []
      | cons b ys => simp [ih]

/-- The prefix of the value of one function of the length of the value of another is
computable in polynomial time, if both functions are. -/
theorem polyTime_take_length [Fintype α] [Fintype β] {f : List Γ → List α}
    {g : List Γ → List β} (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime (fun w => (f w).take (g w).length) :=
  polyTime_of_eq (polyTime_comp (polyTime_zipPad hf hg) (polyTime_filterMap _))
    fun w => filterMap_zipPad_take (f w) (g w)

/-- The value of one function without its prefix of the length of the value of another is
computable in polynomial time, if both functions are. -/
theorem polyTime_drop_length [Fintype α] [Fintype β] {f : List Γ → List α}
    {g : List Γ → List β} (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime (fun w => (f w).drop (g w).length) :=
  polyTime_of_eq (polyTime_comp (polyTime_zipPad hf hg) (polyTime_filterMap _))
    fun w => filterMap_zipPad_drop (f w) (g w)

/-- Cutting or padding the value of a function computable in polynomial time to the length
`p(|w|)`, for a polynomial `p` and a padding letter `a`, is computable in polynomial time. -/
theorem polyTime_padTo [Fintype α] {f : List Γ → List α} (hf : PolyTime f)
    (p : Polynomial ℕ) (a : α) :
    PolyTime (fun w => (f w ++ List.replicate (p.eval w.length) a).take (p.eval w.length)) := by
  have := finite_of_polyTime hf
  have := Fintype.ofFinite Γ
  have hrep : PolyTime (fun w : List Γ => List.replicate (p.eval w.length) a) :=
    polyTime_replicate_eval p a
  exact polyTime_of_eq (polyTime_take_length (polyTime_append hf hrep) hrep) fun w => by simp

/-! ### Tests on two words -/

namespace PaddedZip

/-- The test at a position of the padded zip for equality of two words. -/
def eqLetter [DecidableEq α] : Option α × Option α → Bool
  | (some a, some b) => decide (a = b)
  | _ => false

end PaddedZip

/-- Two words are equal exactly if at every position of their padded zip both have the same
letter. -/
theorem all_zipPad_eq [DecidableEq α] (xs ys : List α) :
    (zipPad xs ys).all eqLetter = decide (xs = ys) := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [eqLetter]
  | cons a xs ih =>
      cases ys with
      | nil => simp [eqLetter]
      | cons b ys => simp [eqLetter, ih]

/-- The test whether the values of two functions computable in polynomial time are equal,
with its answer written as a one-letter word, is computable in polynomial time. -/
theorem polyTime_decide_eq [Fintype α] [DecidableEq α] {f g : List Γ → List α}
    (hf : PolyTime f) (hg : PolyTime g) : PolyTime (fun w => [decide (f w = g w)]) :=
  polyTime_of_eq (polyTime_comp (polyTime_zipPad hf hg) (polyTime_all eqLetter)) fun w => by
    simp [all_zipPad_eq]

namespace PaddedZip

/-- The test at a position of the padded zip for the first word being a prefix of the
second. -/
def prefixLetter [DecidableEq α] : Option α × Option α → Bool
  | (some a, some b) => decide (a = b)
  | (none, _) => true
  | (some _, none) => false

end PaddedZip

/-- A word is a prefix of another exactly if, at every position of their padded zip where
the first word has a letter, the second has the same letter. -/
theorem all_zipPad_prefix [DecidableEq α] (xs ys : List α) :
    (zipPad xs ys).all prefixLetter = decide (xs <+: ys) := by
  induction xs generalizing ys with
  | nil => simp [prefixLetter]
  | cons a xs ih =>
      cases ys with
      | nil => simp [prefixLetter]
      | cons b ys => simp [prefixLetter, ih, List.cons_prefix_cons]

/-- The test whether the value of one function is a prefix of the value of another, with its
answer written as a one-letter word, is computable in polynomial time, if both functions
are. -/
theorem polyTime_decide_prefix [Fintype α] [DecidableEq α] {f g : List Γ → List α}
    (hf : PolyTime f) (hg : PolyTime g) : PolyTime (fun w => [decide (f w <+: g w)]) :=
  polyTime_of_eq (polyTime_comp (polyTime_zipPad hf hg) (polyTime_all prefixLetter)) fun w => by
    simp [all_zipPad_prefix]

/-- The first word is at most as long as the second exactly if the second has a letter at
every position of their padded zip. -/
theorem all_zipPad_length_le (xs : List α) (ys : List β) :
    (zipPad xs ys).all (fun p => p.2.isSome) = decide (xs.length ≤ ys.length) := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
      cases ys with
      | nil => simp
      | cons b ys => simp [ih]

/-- The test whether the value of one function is at most as long as the value of another,
with its answer written as a one-letter word, is computable in polynomial time, if both
functions are. -/
theorem polyTime_decide_length_le [Fintype α] [Fintype β] {f : List Γ → List α}
    {g : List Γ → List β} (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime (fun w => [decide ((f w).length ≤ (g w).length)]) :=
  polyTime_of_eq (polyTime_comp (polyTime_zipPad hf hg) (polyTime_all fun p => p.2.isSome))
    fun w => by simp [all_zipPad_length_le]

/-- The test whether the value of one function is shorter than the value of another, with
its answer written as a one-letter word, is computable in polynomial time, if both functions
are. -/
theorem polyTime_decide_length_lt [Fintype α] [Fintype β] {f : List Γ → List α}
    {g : List Γ → List β} (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime (fun w => [decide ((f w).length < (g w).length)]) :=
  polyTime_of_eq (polyTime_comp (polyTime_decide_length_le hg hf) (polyTime_map not))
    fun w => by
      have h : (!decide ((g w).length ≤ (f w).length)) = decide ((f w).length < (g w).length) := by
        rw [← decide_not]
        exact decide_eq_decide.2 Nat.not_le
      change [!decide ((g w).length ≤ (f w).length)] = _
      rw [h]

/-- The test whether the values of two functions have the same length, with its answer
written as a one-letter word, is computable in polynomial time, if both functions are. -/
theorem polyTime_decide_length_eq [Fintype α] [Fintype β] {f : List Γ → List α}
    {g : List Γ → List β} (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime (fun w => [decide ((f w).length = (g w).length)]) := by
  have := finite_of_polyTime hf
  have := Fintype.ofFinite Γ
  refine polyTime_of_eq (polyTime_comp
    (polyTime_append (polyTime_decide_length_le hf hg) (polyTime_decide_length_le hg hf))
    (polyTime_all id)) fun w => ?_
  simp only [Function.comp_apply, List.cons_append, List.nil_append, List.all_cons,
    List.all_nil, Bool.and_true, id, List.cons.injEq, and_true]
  rw [← Bool.decide_and]
  exact decide_eq_decide.2 ⟨fun h => le_antisymm h.1 h.2, fun h => ⟨h.le, h.ge⟩⟩

/-- A transducer that writes nothing before the end of the word writes the final output of
the state reached. -/
theorem transduce_silent {σ Θ : Type} (step : σ → Θ → σ) (fin : σ → List Ω) (s : σ)
    (l : List Θ) : transduce step (fun _ _ => []) fin s l = fin (l.foldl step s) := by
  induction l generalizing s with
  | nil => rfl
  | cons a l ih => simp [ih]

namespace PaddedZip

/-- The state of the lexicographic comparison after one more position of the padded zip:
undecided as long as the two words agree, and then the answer, given by the first position
where they differ or where one of them ends. -/
def lexStep [LinearOrder α] : Option Bool → Option α × Option α → Option Bool
  | some r, _ => some r
  | none, (some a, some b) => if a = b then none else some (decide (a < b))
  | none, (none, _) => some true
  | none, (some _, none) => some false

end PaddedZip

/-- Once the lexicographic comparison is decided, the answer stays. -/
theorem foldl_lexStep_some [LinearOrder α] (r : Bool) (l : List (Option α × Option α)) :
    l.foldl lexStep (some r) = some r := by
  induction l with
  | nil => rfl
  | cons p l ih => exact ih

/-- The lexicographic comparison along the padded zip decides whether the first word is
smaller than the second in the lexicographic order; undecided at the end means equal. -/
theorem foldl_lexStep_zipPad [LinearOrder α] (xs ys : List α) :
    ((zipPad xs ys).foldl lexStep none).getD false = decide (xs < ys) := by
  induction xs generalizing ys with
  | nil =>
      cases ys with
      | nil => simp
      | cons b ys =>
          have h : (zipPad ([] : List α) (b :: ys)).foldl lexStep none =
              (ys.map fun b => ((none, some b) : Option α × Option α)).foldl lexStep
                (some true) := rfl
          rw [h, foldl_lexStep_some]
          simp
  | cons a xs ih =>
      cases ys with
      | nil =>
          have h : (zipPad (a :: xs) ([] : List α)).foldl lexStep none =
              (zipPad xs ([] : List α)).foldl lexStep (some false) := rfl
          rw [h, foldl_lexStep_some]
          simp
      | cons b ys =>
          by_cases hab : a = b
          · subst hab
            have h : (zipPad (a :: xs) (a :: ys)).foldl lexStep none =
                (zipPad xs ys).foldl lexStep none := by
              simp [lexStep]
            rw [h, ih]
            exact decide_eq_decide.2 (by rw [List.cons_lt_cons_iff]; simp)
          · have h : (zipPad (a :: xs) (b :: ys)).foldl lexStep none =
                (zipPad xs ys).foldl lexStep (some (decide (a < b))) := by
              simp [lexStep, hab]
            rw [h, foldl_lexStep_some, Option.getD_some]
            exact decide_eq_decide.2 (by rw [List.cons_lt_cons_iff]; simp [hab])

/-- The test whether the value of one function is smaller than the value of another in the
lexicographic order of words over a linearly ordered finite alphabet, with its answer written
as a one-letter word, is computable in polynomial time, if both functions are. -/
theorem polyTime_decide_lex_lt [Fintype α] [LinearOrder α] {f g : List Γ → List α}
    (hf : PolyTime f) (hg : PolyTime g) : PolyTime (fun w => [decide (f w < g w)]) :=
  polyTime_of_eq (polyTime_comp (polyTime_zipPad hf hg) (polyTime_transduce (σ := Option Bool)
    lexStep (fun _ _ => []) (fun s => [s.getD false]) none)) fun w => by
      rw [Function.comp_apply, transduce_silent, foldl_lexStep_zipPad]

/-! ### Tests on two binary words -/

/-- Equality of two binary words, with its answer written as a one-letter word, is a function
of two binary words computable in polynomial time. -/
theorem polyTime₂_decide_eq : PolyTime₂ (fun x y => [decide (x = y)]) :=
  polyTime_decide_eq polyTime_pairFst polyTime_pairSnd

/-- The test whether the first of two binary words is a prefix of the second, with its answer
written as a one-letter word, is a function of two binary words computable in polynomial
time. -/
theorem polyTime₂_decide_prefix : PolyTime₂ (fun x y => [decide (x <+: y)]) :=
  polyTime_decide_prefix polyTime_pairFst polyTime_pairSnd

/-- The test whether the first of two binary words is at most as long as the second, with its
answer written as a one-letter word, is a function of two binary words computable in
polynomial time. -/
theorem polyTime₂_decide_length_le : PolyTime₂ (fun x y => [decide (x.length ≤ y.length)]) :=
  polyTime_decide_length_le polyTime_pairFst polyTime_pairSnd

/-- Combining two binary words letter by letter is a function of two binary words computable
in polynomial time. -/
theorem polyTime₂_zipWith (h : Bool → Bool → Ω) : PolyTime₂ (fun x y => List.zipWith h x y) :=
  polyTime_zipWith h polyTime_pairFst polyTime_pairSnd

/-- The test whether the first of two binary words is smaller than the second in the
lexicographic order, with its answer written as a one-letter word, is a function of two binary
words computable in polynomial time. -/
theorem polyTime₂_decide_lex_lt : PolyTime₂ (fun x y => [decide (x < y)]) :=
  polyTime_decide_lex_lt polyTime_pairFst polyTime_pairSnd

/-- The prefix of the first of two binary words of the length of the second is a function of
two binary words computable in polynomial time. -/
theorem polyTime₂_take_length : PolyTime₂ (fun x y => x.take y.length) :=
  polyTime_take_length polyTime_pairFst polyTime_pairSnd

/-- The first of two binary words without its prefix of the length of the second is a
function of two binary words computable in polynomial time. -/
theorem polyTime₂_drop_length : PolyTime₂ (fun x y => x.drop y.length) :=
  polyTime_drop_length polyTime_pairFst polyTime_pairSnd

end Lax238815Proofs.PolyTimeIteration
