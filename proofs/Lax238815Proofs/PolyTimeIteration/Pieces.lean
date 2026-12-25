import Mathlib.Data.Fintype.Vector
import Mathlib.Data.Set.Finite.List
import Lax238815Proofs.PolyTimeIteration.Fold

/-!
# Pieces between separators and blocks of fixed width

* Splitting a word at the first separator: the part before the first letter that fails a test
  and the part from that letter on are computed by sequential transducers
  (`polyTime_takeWhile`, `polyTime_dropWhile`).
* Mapping over pieces: for a function `f` computable in polynomial time, applying `f` to every
  piece between separators and writing the results one after another, each followed by a fixed
  word, is computable in polynomial time (`polyTime_flatMap_splitOnP`,
  `polyTime_flatMap_splitOn`), and so is joining the results with a separator letter
  (`polyTime_intercalate_splitOn`). No bound has to be assumed: every piece is a part of the
  input, so all results together are polynomially long.
* Block coding: cutting a word into consecutive blocks of `k` letters (`blocksOfWidth`) and
  replacing every block by a word is the work of a sequential transducer
  (`polyTime_flatMap_blocksOfWidth`). An incomplete last block is replaced as well, by the word
  given for this shorter block. Cutting a concatenation of blocks of `k` letters gives the
  blocks back (`blocksOfWidth_flatten`). For binary words the complete blocks may be read as
  vectors of `k` bits (`polyTime_flatMap_blocksOfWidth_vector`); these vectors form a finite
  type, so that a word of them can be the counter of a loop.
-/

namespace Lax238815Proofs.PolyTimeIteration

open Polynomial
open Lax238815.PolynomialTime
open Lax238815Proofs.PolyTimeBasics Lax238815Proofs.PolyTimeClosure

variable {Γ Δ : Type}

/-! ### Splitting at the first separator -/

/-- The longest prefix of a word over a finite alphabet all of whose letters satisfy a test is
computable in polynomial time. -/
theorem polyTime_takeWhile [Fintype Γ] (p : Γ → Bool) : PolyTime (List.takeWhile p) := by
  refine polyTime_of_eq (polyTime_transduce (σ := Bool) (fun s x => s && p x)
    (fun s x => if s && p x then [x] else []) (fun _ => []) true) fun w => ?_
  have h : ∀ (w : List Γ) (s : Bool), transduce (σ := Bool) (fun s x => s && p x)
      (fun s x => if s && p x then [x] else []) (fun _ => ([] : List Γ)) s w =
      if s then w.takeWhile p else [] := by
    intro w
    induction w with
    | nil => intro s; cases s <;> rfl
    | cons x xs ih =>
        intro s
        rw [transduce_cons, ih]
        cases s <;> cases hp : p x <;> simp [hp]
  simpa using h w true

/-- A word over a finite alphabet without its longest prefix all of whose letters satisfy a
test is computable in polynomial time. -/
theorem polyTime_dropWhile [Fintype Γ] (p : Γ → Bool) : PolyTime (List.dropWhile p) := by
  refine polyTime_of_eq (polyTime_transduce (σ := Bool) (fun s x => s && p x)
    (fun s x => if s && p x then [] else [x]) (fun _ => []) true) fun w => ?_
  have h : ∀ (w : List Γ) (s : Bool), transduce (σ := Bool) (fun s x => s && p x)
      (fun s x => if s && p x then [] else [x]) (fun _ => ([] : List Γ)) s w =
      if s then w.dropWhile p else w := by
    intro w
    induction w with
    | nil => intro s; cases s <;> rfl
    | cons x xs ih =>
        intro s
        rw [transduce_cons, ih]
        cases s <;> cases hp : p x <;> simp [hp]
  simpa using h w true

/-- The part of a word before its first separator: the letters before the first letter that
satisfies `p`. -/
def beforeSep (p : Γ → Bool) (w : List Γ) : List Γ :=
  w.takeWhile (fun x => !p x)

/-- The part of a word after its first separator: the letters after the first letter that
satisfies `p`; empty if there is no such letter. -/
def afterSep (p : Γ → Bool) (w : List Γ) : List Γ :=
  (w.dropWhile (fun x => !p x)).tail

/-- The part of a word over a finite alphabet before its first separator is computable in
polynomial time. -/
theorem polyTime_beforeSep [Fintype Γ] (p : Γ → Bool) : PolyTime (beforeSep p) :=
  polyTime_takeWhile (Γ := Γ) (fun x => !p x)

/-- The part of a word over a finite alphabet after its first separator is computable in
polynomial time. -/
theorem polyTime_afterSep [Fintype Γ] (p : Γ → Bool) : PolyTime (afterSep p) :=
  (polyTime_comp (polyTime_dropWhile (Γ := Γ) (fun x => !p x)) polyTime_tail :)

/-- A word with a separator is the part before the first separator, the separator, and the
part after it. -/
theorem beforeSep_append_afterSep (p : Γ → Bool) (w : List Γ) (hw : w.any p = true) :
    ∃ s, p s = true ∧ w = beforeSep p w ++ s :: afterSep p w := by
  induction w with
  | nil => simp at hw
  | cons x xs ih =>
      cases hp : p x
      · have hxs : xs.any p = true := by simpa [hp] using hw
        obtain ⟨s, hs, h⟩ := ih hxs
        refine ⟨s, hs, ?_⟩
        simp only [beforeSep, afterSep, List.takeWhile_cons, List.dropWhile_cons, hp,
          Bool.not_false, if_true, List.cons_append] at h ⊢
        rw [← h]
      · exact ⟨x, hp, by simp [beforeSep, afterSep, hp]⟩

/-- No letter before the first separator is a separator. -/
theorem not_p_of_mem_beforeSep {p : Γ → Bool} {w : List Γ} {x : Γ} (hx : x ∈ beforeSep p w) :
    p x = false := by
  simpa using List.all_eq_true.1 (List.all_takeWhile (p := fun x => !p x) (l := w)) x hx

/-- A word without a separator is its own part before the first separator. -/
theorem beforeSep_of_any_eq_false {p : Γ → Bool} {w : List Γ} (hw : w.any p = false) :
    beforeSep p w = w := by
  have h := List.takeWhile_append_of_pos (p := fun x => !p x) (l₁ := w) (l₂ := [])
    (by simpa using hw)
  simpa [beforeSep] using h

/-- A word without a separator has an empty part after the first separator. -/
theorem afterSep_of_any_eq_false {p : Γ → Bool} {w : List Γ} (hw : w.any p = false) :
    afterSep p w = [] := by
  have h := List.dropWhile_append_of_pos (p := fun x => !p x) (l₁ := w) (l₂ := [])
    (by simpa using hw)
  simp only [List.append_nil, List.dropWhile_nil] at h
  rw [afterSep, h, List.tail_nil]

/-- The part before the first separator of a word given as a word `u` without separators, a
separator `s` and a word `v` is `u`. -/
theorem beforeSep_append_cons {p : Γ → Bool} {u : List Γ} {s : Γ} (v : List Γ)
    (hu : ∀ x ∈ u, p x = false) (hs : p s = true) : beforeSep p (u ++ s :: v) = u := by
  rw [beforeSep, List.takeWhile_append_of_pos (by simpa using hu)]
  simp [hs]

/-- The part after the first separator of a word given as a word `u` without separators, a
separator `s` and a word `v` is `v`. -/
theorem afterSep_append_cons {p : Γ → Bool} {u : List Γ} {s : Γ} (v : List Γ)
    (hu : ∀ x ∈ u, p x = false) (hs : p s = true) : afterSep p (u ++ s :: v) = v := by
  rw [afterSep, List.dropWhile_append_of_pos (by simpa using hu)]
  simp [hs]

/-- The pieces of a word between separators: the part before the first separator, and, if
there is a separator, the pieces of the part after it. -/
theorem splitOnP_eq_cons (p : Γ → Bool) (w : List Γ) :
    w.splitOnP p =
      beforeSep p w :: (if w.any p then (afterSep p w).splitOnP p else []) := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
      rw [List.splitOnP_cons_eq_if_modifyHead]
      cases hp : p x
      · rw [ih]
        simp [beforeSep, afterSep, hp]
      · simp [beforeSep, afterSep, hp]

/-- The part after the first separator is not longer than the word. -/
theorem length_afterSep_le (p : Γ → Bool) (w : List Γ) : (afterSep p w).length ≤ w.length := by
  rw [afterSep, List.length_tail]
  exact (Nat.sub_le _ _).trans (List.dropWhile_suffix _).length_le

/-- The part after the first separator has one separator less. -/
theorem length_filter_afterSep (p : Γ → Bool) (w : List Γ) (hw : w.any p = true) :
    ((afterSep p w).filter p).length + 1 = (w.filter p).length := by
  induction w with
  | nil => simp at hw
  | cons x xs ih =>
      cases hp : p x
      · have hxs : xs.any p = true := by simpa [hp] using hw
        have h := ih hxs
        simpa [afterSep, hp] using h
      · simp [afterSep, hp]

/-! ### Mapping over the pieces between separators -/

/-- Reading a counter with one letter for every piece, with the rest of the word as state,
writes the images of the pieces under `f`, each followed by `t`. -/
theorem mapAccum_pieces (p : Γ → Bool) (f : List Γ → List Δ) (t : List Δ) (c : List Unit)
    (w : List Γ) (o : List Δ) (hc : c.length = (w.filter p).length + 1) :
    (mapAccum (fun _ s => afterSep p s) (fun _ s => f (beforeSep p s) ++ t) c w o).2 =
      o ++ (w.splitOnP p).flatMap (fun piece => f piece ++ t) := by
  induction c generalizing w o with
  | nil => simp at hc
  | cons u c ih =>
      rw [MapAccum.mapAccum_cons, splitOnP_eq_cons p w]
      cases hw : w.any p
      · have hnil : w.filter p = [] := by
          rw [List.filter_eq_nil_iff]
          intro a ha
          have := List.any_eq_false.1 hw a ha
          simpa using this
        have hc' : c = [] := by
          rw [hnil] at hc
          exact List.eq_nil_of_length_eq_zero (by simpa using hc)
        subst hc'
        simp
      · have hc' : c.length = ((afterSep p w).filter p).length + 1 := by
          have := length_filter_afterSep p w hw
          simp only [List.length_cons] at hc
          omega
        rw [ih (afterSep p w) _ hc']
        simp

/-- Removing parts up to a separator does not make a word longer. -/
theorem length_foldl_afterSep_le {Θ : Type} (p : Γ → Bool) (l : List Θ) (s : List Γ) :
    (l.foldl (fun s _ => afterSep p s) s).length ≤ s.length := by
  induction l generalizing s with
  | nil => exact le_rfl
  | cons a l ih => exact (ih _).trans (length_afterSep_le p s)

/-- Mapping over pieces is computable in polynomial time. Let `f` be computable in polynomial
time, let `p` be a test for separators and `t` a fixed word. Cut a word at every separator,
apply `f` to every piece, and write the results one after another, each followed by `t`: this
function is computable in polynomial time. -/
theorem polyTime_flatMap_splitOnP [Fintype Γ] [Fintype Δ] (p : Γ → Bool) {f : List Γ → List Δ}
    (hf : PolyTime f) (t : List Δ) :
    PolyTime (fun w : List Γ => (w.splitOnP p).flatMap (fun piece => f piece ++ t)) := by
  have hctr : PolyTime (fun w : List Γ => () :: (w.filter p).map (fun _ => ())) :=
    polyTime_cons () (polyTime_comp (polyTime_filter p) (polyTime_map _))
  refine polyTime_of_eq (polyTime_mapAccum (Θ := Unit) (update := fun _ s => afterSep p s)
    (fun _ => polyTime_afterSep p) (emit := fun _ s => f (beforeSep p s) ++ t)
    (fun _ => polyTime_append_const (polyTime_comp (polyTime_beforeSep p) hf) t) hctr
    (init := id) polyTime_id (q := X) fun w k _ => ?_) fun w => ?_
  · rw [eval_X]
    exact length_foldl_afterSep_le p _ _
  · rw [mapAccum_pieces p f t _ _ _ (by simp), List.nil_append]
    rfl

/-- Mapping over the pieces of a word between the occurrences of a separator letter is
computable in polynomial time: apply a function computable in polynomial time to every piece
and write the results one after another, each followed by a fixed word. -/
theorem polyTime_flatMap_splitOn [Fintype Γ] [Fintype Δ] [BEq Γ] (s : Γ) {f : List Γ → List Δ}
    (hf : PolyTime f) (t : List Δ) :
    PolyTime (fun w : List Γ => (w.splitOn s).flatMap (fun piece => f piece ++ t)) :=
  polyTime_flatMap_splitOnP (· == s) hf t

/-- Writing the words of a non-empty list one after another, each followed by a letter, and
removing the last letter joins the words with the letter between them. -/
theorem dropLast_flatMap_append_singleton (a : Δ) (L : List (List Δ)) (hL : L ≠ []) :
    (L.flatMap (fun x => x ++ [a])).dropLast = [a].intercalate L := by
  induction L with
  | nil => exact absurd rfl hL
  | cons x L ih =>
      cases L with
      | nil => simp [List.intercalate]
      | cons y L =>
          have h := ih (by simp)
          rw [List.flatMap_cons, List.dropLast_append_of_ne_nil (by simp), h]
          simp [List.intercalate, List.intersperse_cons_cons]

/-- Removing the last letter of a word over a finite alphabet is computable in polynomial
time. -/
theorem polyTime_dropLast [Fintype Γ] : PolyTime (List.dropLast : List Γ → List Γ) :=
  polyTime_of_eq (polyTime_comp (polyTime_comp polyTime_reverse polyTime_tail) polyTime_reverse)
    fun w => by simp [List.tail_reverse]

/-- Mapping over pieces and joining the results is computable in polynomial time: cut a word
at every occurrence of a separator letter, apply a function computable in polynomial time to
every piece, and join the results with a letter between them. -/
theorem polyTime_intercalate_splitOn [Fintype Γ] [Fintype Δ] [BEq Γ] (s : Γ)
    {f : List Γ → List Δ} (hf : PolyTime f) (a : Δ) :
    PolyTime (fun w : List Γ => [a].intercalate ((w.splitOn s).map f)) := by
  refine polyTime_of_eq (polyTime_comp (polyTime_flatMap_splitOn s hf [a]) polyTime_dropLast)
    fun w => ?_
  have h := dropLast_flatMap_append_singleton a ((w.splitOn s).map f) (by simp)
  rw [← h, List.flatMap_map]
  rfl

/-! ### Blocks of fixed width -/

/-- The consecutive blocks of `k` letters of a word, for `k > 0`. The last block is shorter if
the length of the word is not a multiple of `k`; the empty word has no blocks. For `k = 0`
there are no blocks (`blocksOfWidth_zero`); here the function differs from `List.toChunks`,
which gives a non-empty word as one block. -/
def blocksOfWidth (k : ℕ) (w : List Γ) : List (List Γ) :=
  if _h : k = 0 ∨ w = [] then [] else w.take k :: blocksOfWidth k (w.drop k)
termination_by w.length
decreasing_by
  have h₁ : k ≠ 0 := fun hk => _h (Or.inl hk)
  have h₂ : w.length ≠ 0 := fun hw => _h (Or.inr (List.eq_nil_of_length_eq_zero hw))
  rw [List.length_drop]
  omega

/-- The empty word has no blocks. -/
@[simp] theorem blocksOfWidth_nil (k : ℕ) : blocksOfWidth k ([] : List Γ) = [] := by
  rw [blocksOfWidth]
  simp

/-- There are no blocks of width `0`. -/
@[simp] theorem blocksOfWidth_zero (w : List Γ) : blocksOfWidth 0 w = [] := by
  rw [blocksOfWidth]
  simp

/-- A non-empty word of at most `k` letters is its only block. -/
theorem blocksOfWidth_of_length_le {k : ℕ} {w : List Γ} (hw : w ≠ []) (hk : w.length ≤ k) :
    blocksOfWidth k w = [w] := by
  have hk₀ : k ≠ 0 := fun h => hw (List.eq_nil_of_length_eq_zero (by omega))
  rw [blocksOfWidth, dif_neg (by simp [hk₀, hw]), List.take_of_length_le hk,
    List.drop_of_length_le hk, blocksOfWidth_nil]

/-- A word that starts with `k` letters has these letters as its first block. -/
theorem blocksOfWidth_append {k : ℕ} (u v : List Γ) (hk : k ≠ 0) (hu : u.length = k) :
    blocksOfWidth k (u ++ v) = u :: blocksOfWidth k v := by
  have hne : u ++ v ≠ [] := by
    intro h
    have := congrArg List.length h
    simp only [List.length_append, List.length_nil] at this
    omega
  rw [blocksOfWidth, dif_neg (by simp [hk, hne]), ← hu, List.take_left, List.drop_left]

/-- Cutting the concatenation of words of `k` letters each, for `k > 0`, into blocks of `k`
letters gives these words back. -/
theorem blocksOfWidth_flatten {k : ℕ} (hk : k ≠ 0) (L : List (List Γ))
    (hL : ∀ u ∈ L, u.length = k) : blocksOfWidth k L.flatten = L := by
  induction L with
  | nil => simp
  | cons u L ih =>
      rw [List.flatten_cons, blocksOfWidth_append _ _ hk (hL u (by simp)),
        ih fun v hv => hL v (by simp [hv])]

/-- The blocks of a word, written one after another, give the word back. -/
theorem flatten_blocksOfWidth {k : ℕ} (hk : k ≠ 0) (w : List Γ) :
    (blocksOfWidth k w).flatten = w := by
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | _ n ih =>
      by_cases hw : w = []
      · simp [hw]
      · have hlen : (w.drop k).length < n := by
          have : w.length ≠ 0 := fun h => hw (List.eq_nil_of_length_eq_zero h)
          rw [List.length_drop]
          omega
        rw [blocksOfWidth, dif_neg (by simp [hk, hw]), List.flatten_cons, ih _ hlen _ rfl,
          List.take_append_drop]

/-- Every block has at most `k` letters. -/
theorem length_le_of_mem_blocksOfWidth {k : ℕ} {w u : List Γ} (hu : u ∈ blocksOfWidth k w) :
    u.length ≤ k := by
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | _ n ih =>
      rw [blocksOfWidth] at hu
      split at hu
      · simp at hu
      · rename_i hw
        have hk : k ≠ 0 := fun h => hw (Or.inl h)
        have hlen : (w.drop k).length < n := by
          have : w.length ≠ 0 := fun h => hw (Or.inr (List.eq_nil_of_length_eq_zero h))
          rw [List.length_drop]
          omega
        rcases List.mem_cons.1 hu with rfl | hu
        · exact List.length_take_le _ _
        · exact ih _ hlen hu rfl

namespace BlockCoding

/-- The states of the block transducer: the letters of the block read so far, fewer than
`k`. -/
abbrev Buffer (Γ : Type) (k : ℕ) : Type :=
  {l : List Γ | l.length < k}

/-- There are finitely many states. The instance is scoped: it is found only where the
namespace `BlockCoding` is open, and not for other sets of words of bounded length. -/
noncomputable scoped instance instFintypeBuffer [Fintype Γ] (k : ℕ) : Fintype (Buffer Γ k) :=
  (List.finite_length_lt Γ k).fintype

variable {k : ℕ} (hk : 0 < k)

/-- The empty buffer. -/
def emptyBuffer : Buffer Γ k :=
  ⟨[], hk⟩

/-- The state after one more letter: the buffer with the letter, or the empty buffer if this
completes a block. -/
def next (b : Buffer Γ k) (x : Γ) : Buffer Γ k :=
  if h : b.1.length + 1 < k then ⟨b.1 ++ [x], by simpa using h⟩ else emptyBuffer hk

/-- What is written on a letter: the word for the block, if the letter completes one. -/
def written (h : List Γ → List Δ) (b : Buffer Γ k) (x : Γ) : List Δ :=
  if b.1.length + 1 < k then [] else h (b.1 ++ [x])

/-- What is written at the end of the word: the word for the incomplete last block, if there
is one. -/
def last (h : List Γ → List Δ) (b : Buffer Γ k) : List Δ :=
  if b.1 = [] then [] else h b.1

/-- From a buffer `b`, the block transducer writes the words for the blocks of `b` followed by
the rest of the word. -/
theorem transduce_eq (h : List Γ → List Δ) (w : List Γ) (b : Buffer Γ k) :
    transduce (next hk) (written h) (last h) b w = (blocksOfWidth k (b.1 ++ w)).flatMap h := by
  induction w generalizing b with
  | nil =>
      rw [transduce_nil, List.append_nil, last]
      split
      · rename_i hb
        rw [hb, blocksOfWidth_nil]
        rfl
      · rename_i hb
        rw [blocksOfWidth_of_length_le hb (Nat.le_of_lt b.2)]
        simp
  | cons x w ih =>
      rw [transduce_cons, ih, written, next]
      split
      · rename_i hb
        simp
      · rename_i hb
        have hlen : (b.1 ++ [x]).length = k := by
          have hb₂ : b.1.length < k := b.2
          simp only [List.length_append, List.length_singleton]
          omega
        have happ : b.1 ++ x :: w = (b.1 ++ [x]) ++ w := by simp
        rw [happ, blocksOfWidth_append _ _ (by omega) hlen]
        simp [emptyBuffer]

end BlockCoding

open BlockCoding in
/-- Block coding is computable in polynomial time: cutting a word over a finite alphabet into
consecutive blocks of `k` letters and replacing every block `u` by the word `h u` is the work
of a sequential transducer. If the length of the word is not a multiple of `k`, the incomplete
last block `u` is replaced by `h u` as well. -/
theorem polyTime_flatMap_blocksOfWidth [Fintype Γ] (k : ℕ) (h : List Γ → List Δ) :
    PolyTime (fun w : List Γ => (blocksOfWidth k w).flatMap h) := by
  rcases Nat.eq_zero_or_pos k with hk | hk
  · refine polyTime_of_eq (polyTime_const (Γ := Γ) ([] : List Δ)) fun w => ?_
    rw [blocksOfWidth, dif_pos (Or.inl hk)]
    rfl
  · exact polyTime_of_eq (polyTime_transduce (next hk) (written h) (last h) (emptyBuffer hk))
      fun w => transduce_eq hk h w (emptyBuffer hk)

/-- Block decoding of binary words: cutting a binary word into blocks of `k` bits and
replacing every complete block by a word, given as a function of the `k` bits, is computable
in polynomial time; an incomplete last block is dropped. With `h v = [v]` the function writes
the word of the complete blocks, a word over the finite alphabet `List.Vector Bool k`. -/
theorem polyTime_flatMap_blocksOfWidth_vector (k : ℕ) (h : List.Vector Bool k → List Δ) :
    PolyTime (fun w : List Bool =>
      (blocksOfWidth k w).flatMap (fun u => if hu : u.length = k then h ⟨u, hu⟩ else [])) :=
  polyTime_flatMap_blocksOfWidth k _

end Lax238815Proofs.PolyTimeIteration
