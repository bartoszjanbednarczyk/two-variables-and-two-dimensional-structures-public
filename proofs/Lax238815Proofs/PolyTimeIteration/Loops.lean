import Lax238815Proofs.PolyTimeIteration

/-!
# Numbers in unary, bounded loops and tables

A number that depends on a word is handled in polynomial time by writing it in unary
(`PolyNat`). This file collects what the loops of `Lax238815Proofs.PolyTimeIteration` give for
such numbers:

* closure of `PolyNat` under lengths, constants, sums, products, composition and case
  distinction (`polyNat_length`, `polyNat_const`, `polyNat_add`, `polyNat_mul`, `polyNat_comp`,
  `polyNat_cond`), and the number of ones of a word (`polyNat_count`);
* comparisons of two such numbers (`polyTime_test_le`, `polyTime_test_lt`, `polyTime_test_eq`),
  and cutting a word at such a number (`polyTime_dropN`, `polyTime_takeN`, `polyTime_getD`);
* a loop over `c < N` whose body reads `c` in unary in front of the input (`loopEnc`,
  `mapAccum_loop`, `polyTime_rangeFlatMap`), with the loop variable and the input read back
  (`polyNat_loopVar`, `polyTime_loopInput`);
* tables of a Boolean function of two numbers below `N`, row by row (`boolTable`,
  `polyTime_boolTable`), their entries, their length and their behaviour under negation,
  combination and conjunction of the entries (`getElem?_boolTable`, `getD_boolTable`,
  `length_boolTable`, `map_not_boolTable`, `zipWith_boolTable`, `all_boolTable`), and bounded
  universal and existential tests (`polyTime_allBelow`, `polyTime_anyBelow`).

This file builds on `Lax238815Proofs.PolyTimeIteration` and is not imported by it; import it
directly.
-/

namespace Lax238815Proofs.PolyTimeIteration

open Polynomial
open Lax238815.PolynomialTime
open Lax238815Proofs.PolyTimeBasics Lax238815Proofs.PolyTimeClosure

/-! ### Numbers in unary -/

/-- A number depending on a word is written in unary in polynomial time: the word of `n w`
letters is computable in polynomial time from `w`. -/
def PolyNat {Γ : Type} (n : List Γ → ℕ) : Prop :=
  PolyTime (fun w => List.replicate (n w) ())

/-- The length of a word over a finite alphabet computable in polynomial time is written in
unary in polynomial time. -/
theorem polyNat_length {Γ Δ : Type} [Fintype Δ] {f : List Γ → List Δ} (hf : PolyTime f) :
    PolyNat (fun w => (f w).length) :=
  polyTime_of_eq (polyTime_comp hf (polyTime_map fun _ => ())) fun w => by simp

/-- A constant number is written in unary in polynomial time. -/
theorem polyNat_const {Γ : Type} [Fintype Γ] (c : ℕ) : PolyNat (fun _ : List Γ => c) :=
  polyTime_const _

/-- The sum of two numbers written in unary in polynomial time is one as well. -/
theorem polyNat_add {Γ : Type} {n m : List Γ → ℕ} (hn : PolyNat n) (hm : PolyNat m) :
    PolyNat (fun w => n w + m w) :=
  polyTime_of_eq (polyTime_append hn hm) fun _ => (List.replicate_add _ _ _).symm

/-- The product of two numbers written in unary in polynomial time is one as well. -/
theorem polyNat_mul {Γ : Type} {n m : List Γ → ℕ} (hn : PolyNat n) (hm : PolyNat m) :
    PolyNat (fun w => n w * m w) :=
  polyTime_of_eq (polyTime_replicate_length_mul hn hm ()) fun w => by simp

/-- A number written in unary in polynomial time, taken at the value of a function computable
in polynomial time, is one as well. -/
theorem polyNat_comp {Γ Γ' : Type} {g : List Γ' → List Γ} (hg : PolyTime g)
    {n : List Γ → ℕ} (hn : PolyNat n) : PolyNat (fun w => n (g w)) :=
  polyTime_comp hg hn

/-- A case distinction by a test computable in polynomial time between two numbers written in
unary in polynomial time is one as well. -/
theorem polyNat_cond {Γ : Type} {c : List Γ → Bool} (hc : PolyTime fun w => [c w])
    {n m : List Γ → ℕ} (hn : PolyNat n) (hm : PolyNat m) :
    PolyNat (fun w => if c w then n w else m w) :=
  polyTime_of_eq (polyTime_cond hc hn hm) fun w => by cases h : c w <;> simp [h]

/-- The test `n ≤ m` of two numbers written in unary in polynomial time is computable in
polynomial time. -/
theorem polyTime_test_le {Γ : Type} {n m : List Γ → ℕ} (hn : PolyNat n)
    (hm : PolyNat m) : PolyTime (fun w => [decide (n w ≤ m w)]) :=
  polyTime_of_eq (polyTime_decide_length_le hn hm) fun w => by simp

/-- The test `n < m` of two numbers written in unary in polynomial time is computable in
polynomial time. -/
theorem polyTime_test_lt {Γ : Type} {n m : List Γ → ℕ} (hn : PolyNat n)
    (hm : PolyNat m) : PolyTime (fun w => [decide (n w < m w)]) :=
  polyTime_of_eq (polyTime_decide_length_lt hn hm) fun w => by simp

/-- The test `n = m` of two numbers written in unary in polynomial time is computable in
polynomial time. -/
theorem polyTime_test_eq {Γ : Type} {n m : List Γ → ℕ} (hn : PolyNat n)
    (hm : PolyNat m) : PolyTime (fun w => [decide (n w = m w)]) :=
  polyTime_of_eq (polyTime_decide_length_eq hn hm) fun w => by simp

/-- If `D` is computable in polynomial time and the number `n` is written in unary in
polynomial time (`PolyNat n`), then dropping the first `n w` letters of `D w` is computable in
polynomial time. -/
theorem polyTime_dropN {Γ Δ : Type} [Fintype Δ] {D : List Γ → List Δ} (hD : PolyTime D)
    {n : List Γ → ℕ} (hn : PolyNat n) : PolyTime (fun w => (D w).drop (n w)) :=
  polyTime_of_eq (polyTime_drop_length hD hn) fun w => by simp

/-- If `D` is computable in polynomial time and the number `n` is written in unary in
polynomial time (`PolyNat n`), then keeping the first `n w` letters of `D w` is computable in
polynomial time. -/
theorem polyTime_takeN {Γ Δ : Type} [Fintype Δ] {D : List Γ → List Δ} (hD : PolyTime D)
    {n : List Γ → ℕ} (hn : PolyNat n) : PolyTime (fun w => (D w).take (n w)) :=
  polyTime_of_eq (polyTime_take_length hD hn) fun w => by simp

/-- The bit of a word computable in polynomial time at a place written in unary in polynomial
time, `false` beyond the end, is computable in polynomial time. -/
theorem polyTime_getD {Γ : Type} {D : List Γ → List Bool} (hD : PolyTime D)
    {n : List Γ → ℕ} (hn : PolyNat n) : PolyTime (fun w => [(D w).getD (n w) false]) :=
  polyTime_of_eq (polyTime_comp (polyTime_dropN hD hn) (polyTime_ofHead fun o => [o.getD false]))
    fun w => by simp [List.head?_drop, List.getD_eq_getElem?_getD]

/-- The number of ones of a word computable in polynomial time is written in unary in
polynomial time. -/
theorem polyNat_count {Γ : Type} {D : List Γ → List Bool} (hD : PolyTime D) :
    PolyNat (fun w => (D w).count true) :=
  polyTime_of_eq (polyNat_length (polyTime_comp hD (polyTime_filter (fun b : Bool => b))))
    fun w => by simp [List.count_eq_length_filter]

/-! ### Loops over a number in unary -/

/-- A loop variable `c` in unary in front of a word. -/
def loopEnc {Γ : Type} (c : ℕ) (w : List Γ) : List (Unit ⊕ Γ) :=
  List.replicate c (Sum.inl ()) ++ w.map Sum.inr

/-- The letters of the first kind of a loop encoding are its `c` letters of the loop
variable. -/
@[simp] theorem lefts_loopEnc {Γ : Type} (c : ℕ) (w : List Γ) :
    lefts (loopEnc c w) = List.replicate c () := by
  simp only [loopEnc, lefts_append, lefts_map_inr, List.append_nil]
  induction c with
  | zero => rfl
  | succ c ih => simpa [List.replicate_succ] using ih

/-- The letters of the second kind of a loop encoding are the word. -/
@[simp] theorem rights_loopEnc {Γ : Type} (c : ℕ) (w : List Γ) :
    rights (loopEnc c w) = w := by
  simp only [loopEnc, rights_append, rights_map_inr]
  induction c with
  | zero => rfl
  | succ c ih => simpa [List.replicate_succ] using ih

/-- The loop variable of a loop encoding, read back in unary, is computable in polynomial
time. -/
theorem polyNat_loopVar {Γ : Type} [Fintype Γ] :
    PolyNat (fun u : List (Unit ⊕ Γ) => (lefts u).length) :=
  polyNat_length (polyTime_filterMap _)

/-- The word of a loop encoding, read back, is computable in polynomial time. -/
theorem polyTime_loopInput {Γ : Type} [Fintype Γ] :
    PolyTime (fun u : List (Unit ⊕ Γ) => rights u) :=
  polyTime_filterMap _

/-- The output of `n` rounds of the loop from the loop value `c`, after the output `o`: `o`,
then the words that the body writes at `c, …, c + n - 1`, each read in unary in front of `w`. -/
theorem mapAccum_loop {Γ Δ : Type} (G : List (Unit ⊕ Γ) → List Δ) (w : List Γ) (n c : ℕ)
    (o : List Δ) :
    (mapAccum (fun _ s => Sum.inl () :: s) (fun _ s => G s) (List.replicate n ())
      (loopEnc c w) o).2 = o ++ (List.range' c n).flatMap (fun c => G (loopEnc c w)) := by
  induction n generalizing c o with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, MapAccum.mapAccum_cons]
    have : Sum.inl () :: loopEnc c w = loopEnc (c + 1) w := by
      simp [loopEnc, List.replicate_succ]
    rw [this, ih, List.range'_succ, List.flatMap_cons, List.append_assoc]

/-- A loop over `c < N`, for `N` written in unary in polynomial time, whose body is computable
in polynomial time on `c` in unary in front of the input, is computable in polynomial time. -/
theorem polyTime_rangeFlatMap {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {N : List Γ → ℕ}
    (hN : PolyNat N) {G : List (Unit ⊕ Γ) → List Δ} (hG : PolyTime G) :
    PolyTime (fun w => (List.range (N w)).flatMap (fun c => G (loopEnc c w))) := by
  obtain ⟨pN, hpN⟩ := polyTime_length_le hN
  refine polyTime_of_eq (polyTime_mapAccum (update := fun (_ : Unit) s => Sum.inl () :: s)
    (fun _ => polyTime_cons _ polyTime_id) (emit := fun _ s => G s) (fun _ => hG)
    (ctr := fun w => List.replicate (N w) ()) hN (init := fun w => w.map Sum.inr)
    (polyTime_map _) (q := X + pN) fun w k _ => ?_) fun w => ?_
  · have h := length_foldl_le_add_mul (step := fun (_ : Unit) (s : List (Unit ⊕ Γ)) =>
      Sum.inl () :: s) (c := 1) (fun _ x => by simp) ((List.replicate (N w) ()).take k)
      (w.map Sum.inr)
    have h₂ := hpN w
    simp only [List.length_replicate] at h₂
    have h₃ : ((List.replicate (N w) ()).take k).length ≤ N w := by simp
    simp only [List.length_map, mul_one] at h
    simp only [eval_add, eval_X]
    omega
  · have := mapAccum_loop G w (N w) 0 []
    simp only [loopEnc, List.replicate_zero, List.nil_append] at this
    rw [this, List.range_eq_range']
    rfl

/-! ### Tables and bounded tests -/

/-- The table of a Boolean function of two numbers below `N`, row by row: the entry of `(a, b)`
is at place `a * N + b`. -/
def boolTable (N : ℕ) (F : ℕ → ℕ → Bool) : List Bool :=
  (List.range N).flatMap (fun a => (List.range N).map (F a))

/-- A table of size `N` has `N * N` entries. -/
theorem length_boolTable (N : ℕ) (F : ℕ → ℕ → Bool) : (boolTable N F).length = N * N := by
  simp [boolTable, List.length_flatMap]

/-- In `M` rows of `N` entries, written row by row, the entry of `(a, b)` is at place
`a * N + b`, for `a < M` and `b < N`. -/
theorem getElem?_boolTableRows (M N : ℕ) (F : ℕ → ℕ → Bool) {a b : ℕ} (ha : a < M)
    (hb : b < N) :
    ((List.range M).flatMap (fun a => (List.range N).map (F a)))[a * N + b]? = some (F a b) := by
  induction M with
  | zero => omega
  | succ M ih =>
    have hlen : ((List.range M).flatMap (fun a => (List.range N).map (F a))).length = M * N := by
      simp [List.length_flatMap]
    rw [List.range_succ, List.flatMap_append]
    rcases Nat.lt_succ_iff_lt_or_eq.mp ha with h | rfl
    · rw [List.getElem?_append_left (by rw [hlen]; nlinarith), ih h]
    · rw [List.getElem?_append_right (by rw [hlen]; omega), hlen]
      simp [hb]

/-- The entry of `(a, b)` of a table of size `N` is at place `a * N + b`, for `a, b < N`. -/
theorem getElem?_boolTable (N : ℕ) (F : ℕ → ℕ → Bool) {a b : ℕ} (ha : a < N)
    (hb : b < N) : (boolTable N F)[a * N + b]? = some (F a b) :=
  getElem?_boolTableRows N N F ha hb

/-- The entry of `(a, b)` of a table of size `N` is at place `a * N + b`, for `a, b < N`, read
with the default `false`. -/
theorem getD_boolTable (N : ℕ) (F : ℕ → ℕ → Bool) {a b : ℕ} (ha : a < N)
    (hb : b < N) : (boolTable N F).getD (a * N + b) false = F a b := by
  rw [List.getD_eq_getElem?_getD, getElem?_boolTable N F ha hb]
  rfl

/-- The place `i` of a table of size `N` holds the entry of `(i / N, i % N)` if `i < N * N`,
and nothing otherwise. -/
theorem getElem?_boolTable' (N : ℕ) (F : ℕ → ℕ → Bool) (i : ℕ) :
    (boolTable N F)[i]? = if i < N * N then some (F (i / N) (i % N)) else none := by
  split_ifs with h
  · have hN : 0 < N := by
      rcases Nat.eq_zero_or_pos N with h' | h'
      · simp [h'] at h
      · exact h'
    have := getElem?_boolTable N F (a := i / N) (b := i % N)
      (Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm] using h)) (Nat.mod_lt _ hN)
    rwa [Nat.div_add_mod'] at this
  · rw [List.getElem?_eq_none]
    rw [length_boolTable]
    omega

/-- Two functions that agree at all `a, b < N` have the same table of size `N`. -/
theorem boolTable_congr {N : ℕ} {F G : ℕ → ℕ → Bool}
    (h : ∀ a < N, ∀ b < N, F a b = G a b) : boolTable N F = boolTable N G := by
  refine List.flatMap_congr fun a ha => List.map_congr_left fun b hb => ?_
  exact h a (List.mem_range.mp ha) b (List.mem_range.mp hb)

/-- Negating every entry of a table gives the table of the negated function. -/
theorem map_not_boolTable (N : ℕ) (F : ℕ → ℕ → Bool) :
    (boolTable N F).map not = boolTable N (fun a b => !F a b) := by
  simp [boolTable, List.map_flatMap, Function.comp_def]

/-- Combining two tables of size `N` entry by entry with `f` gives the table of size `N` of the
two functions combined with `f`. -/
theorem zipWith_boolTable (f : Bool → Bool → Bool) (N : ℕ) (F G : ℕ → ℕ → Bool) :
    List.zipWith f (boolTable N F) (boolTable N G) =
      boolTable N (fun a b => f (F a b) (G a b)) := by
  refine List.ext_getElem? fun i => ?_
  rw [List.getElem?_zipWith, getElem?_boolTable', getElem?_boolTable', getElem?_boolTable']
  split_ifs <;> rfl

/-- All entries of a table of size `N` are true if and only if the function is true at all
`a, b < N`. -/
theorem all_boolTable (N : ℕ) (F : ℕ → ℕ → Bool) :
    (boolTable N F).all id = true ↔ ∀ a < N, ∀ b < N, F a b = true := by
  simp [boolTable]

/-- A table of size `N`, for `N` written in unary in polynomial time, is computable in
polynomial time if its entry `F a b w` is decided by a test `G` computable in polynomial time
on `b` in unary in front of `a` in unary in front of `w`. -/
theorem polyTime_boolTable {Γ : Type} [Fintype Γ] {N : List Γ → ℕ} (hN : PolyNat N)
    {F : ℕ → ℕ → List Γ → Bool} {G : List (Unit ⊕ (Unit ⊕ Γ)) → Bool}
    (hG : PolyTime fun u => [G u]) (hFG : ∀ a b w, G (loopEnc b (loopEnc a w)) = F a b w) :
    PolyTime (fun w => boolTable (N w) (fun a b => F a b w)) := by
  have h₁ := polyTime_rangeFlatMap (polyNat_comp polyTime_loopInput hN) hG
  refine polyTime_of_eq (polyTime_rangeFlatMap hN h₁) fun w => ?_
  simp only [rights_loopEnc, hFG, boolTable, List.map_eq_flatMap]

/-- The bounded universal test `∀ c < N, T c w`, for `N` written in unary in polynomial time, is
computable in polynomial time if `T c w` is decided by a test `G` computable in polynomial time
on `c` in unary in front of `w`. -/
theorem polyTime_allBelow {Γ : Type} [Fintype Γ] {N : List Γ → ℕ} (hN : PolyNat N)
    {T : ℕ → List Γ → Bool} {G : List (Unit ⊕ Γ) → Bool} (hG : PolyTime fun u => [G u])
    (hTG : ∀ c w, G (loopEnc c w) = T c w) :
    PolyTime (fun w => [(List.range (N w)).all (fun c => T c w)]) := by
  refine polyTime_of_eq (polyTime_comp (polyTime_rangeFlatMap hN hG) (polyTime_all id))
    fun w => ?_
  simp [hTG]

/-- The bounded existential test `∃ c < N, T c w`, for `N` written in unary in polynomial time,
is computable in polynomial time if `T c w` is decided by a test `G` computable in polynomial
time on `c` in unary in front of `w`. -/
theorem polyTime_anyBelow {Γ : Type} [Fintype Γ] {N : List Γ → ℕ} (hN : PolyNat N)
    {T : ℕ → List Γ → Bool} {G : List (Unit ⊕ Γ) → Bool} (hG : PolyTime fun u => [G u])
    (hTG : ∀ c w, G (loopEnc c w) = T c w) :
    PolyTime (fun w => [(List.range (N w)).any (fun c => T c w)]) := by
  refine polyTime_of_eq (polyTime_comp (polyTime_rangeFlatMap hN hG) (polyTime_any id))
    fun w => ?_
  simp [hTG]

end Lax238815Proofs.PolyTimeIteration
