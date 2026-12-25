import Lax238815.BoundedTiling
import Lax238815Proofs.CodeFacts
import Lax238815Proofs.PolyTimeClosure
import Lax238815Proofs.PolyTimeIteration
import Lax238815Proofs.TimeBridge
import Lax238815Proofs.TimeToTiling

/-!
# Nondeterministic exponential time is closed under polynomial-time reductions

Every language that reduces in polynomial time to a language in `NExpTime` is in `NExpTime`
(`mem_NEXPTIME_of_reduces`).

No machine is composed by hand. A language `B` in `NExpTime` reduces in polynomial time to a
bounded tiling problem with grids of side `2 ^ q(n)`, by the lemma that nondeterministic
exponential time reduces to bounded tiling, as proved in `Lax238815Proofs.TimeToTiling`; so a
language `A` that reduces to `B` reduces to the same tiling problem. For such a language, a
tiling of the grid is a certificate of exponential length (`nexptime_of_reduces_tiling`). A
tiling is written as a word over the colours and a separator, its rows one after another, each
followed by the separator (`gridWord`); a word that passes five tests on its length, its first
row, its vertical and horizontal neighbours and its first letters writes a tiling (`IsGrid`,
`tiling_of_grid`, `grid_of_tiling`). The word is read from a binary certificate in blocks of
`k + 1` bits, one for every letter (`readBlocks`, `exists_readBlocks`). The tests are computable
in polynomial time (`checks`, `checks_iff`, `polyTime_checks`), and the verifier lemma
`Lax238815Proofs.TimeBridge.nexptime_of_verifier'` turns them into a nondeterministic machine of
exponential running time.
-/

namespace Lax238815Proofs.NexptimeClosure

open Lax434930.PolynomialTime
open Lax238815.DecisionProblems Lax238815.PolynomialTime
open Lax238815.BoundedTiling
open Lax238815Proofs.CodeFacts Lax238815Proofs.PolyTimeClosure
open Lax238815Proofs.PolyTimeIteration

/-! ### Tilings written as words -/

/-- If the first `n` letters of a word pass a test and the next letter fails it, then the
longest prefix whose letters pass the test has `n` letters. -/
theorem length_takeWhile_eq {α : Type} (p : α → Bool) :
    ∀ (l : List α) (n : ℕ) (hn : n < l.length),
      (∀ i (hi : i < n), p (l[i]'(hi.trans hn)) = true) → p l[n] = false →
      (l.takeWhile p).length = n
  | [], n, hn, _, _ => absurd hn (Nat.not_lt_zero _)
  | a :: l, 0, _, _, h₂ => by
    have h : p a = false := h₂
    simp [List.takeWhile, h]
  | a :: l, n + 1, hn, h₁, h₂ => by
    have ha : p a = true := h₁ 0 (Nat.succ_pos n)
    have hn' : n < l.length := Nat.lt_of_succ_lt_succ hn
    have ih := length_takeWhile_eq p l n hn'
      (fun i hi => h₁ (i + 1) (Nat.succ_lt_succ hi)) h₂
    simp [List.takeWhile, ha, ih]

/-- The letters of the longest prefix whose letters pass a test pass the test, and the
letter after the prefix fails it. -/
theorem takeWhile_spec {α : Type} (p : α → Bool) :
    ∀ (l : List α) (n : ℕ), (l.takeWhile p).length = n →
      (∀ i (_ : i < n) (hl : i < l.length), p l[i] = true) ∧
        ∀ hn : n < l.length, p l[n] = false
  | [], n, _ => ⟨fun i _ hl => absurd hl (Nat.not_lt_zero _),
      fun hn => absurd hn (Nat.not_lt_zero _)⟩
  | a :: l, n, h => by
    by_cases ha : p a = true
    · rw [List.takeWhile_cons_of_pos ha, List.length_cons] at h
      obtain ⟨ih₁, ih₂⟩ := takeWhile_spec p l _ rfl
      subst h
      refine ⟨fun i hi hl => ?_, fun hn => ?_⟩
      · cases i with
        | zero => exact ha
        | succ i => exact ih₁ i (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hl)
      · exact ih₂ (Nat.lt_of_succ_lt_succ hn)
    · rw [List.takeWhile_cons_of_neg ha, List.length_nil] at h
      subst h
      exact ⟨fun i hi _ => absurd hi (Nat.not_lt_zero _), fun _ => by simpa using ha⟩

/-- What remains after the longest prefix whose letters pass a test. -/
theorem dropWhile_eq_drop {α : Type} (p : α → Bool) (l : List α) :
    l.dropWhile p = l.drop (l.takeWhile p).length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases ha : p a = true
    · simp [List.takeWhile_cons_of_pos ha, List.dropWhile_cons_of_pos ha, ih]
    · simp [List.takeWhile_cons_of_neg ha, List.dropWhile_cons_of_neg ha]

/-- A test holds of all pairs of a letter of a word and the letter `n` places later exactly
if it holds of these pairs position by position. -/
theorem all_zip_drop {α : Type} (f : α × α → Bool) (d : α) (l : List α)
    (n : ℕ) :
    (List.zip l (l.drop n)).all f = true ↔
      ∀ p, p + n < l.length → f (l.getD p d, l.getD (p + n) d) = true := by
  rw [List.all_eq_true]
  constructor
  · intro h p hp
    have hp' : p < (List.zip l (l.drop n)).length := by
      rw [List.length_zip, List.length_drop]
      omega
    have := h _ (List.getElem_mem hp')
    rw [List.getElem_zip, List.getElem_drop] at this
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ hp]
    simpa only [Nat.add_comm n p] using this
  · intro h x hx
    obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem hx
    rw [List.length_zip, List.length_drop] at hp
    have := h p (by omega)
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at this
    rw [List.getElem_zip, List.getElem_drop]
    simpa only [Nat.add_comm n p] using this


open Classical in
/-- The test on a letter of a tiling word and the letter one row above it: two separators,
or two colours that respect the vertical constraints. -/
noncomputable def vOK {C : Type} (T : TilingSystem C) :
    Option C × Option C → Bool
  | (none, none) => true
  | (some x, some y) => decide (T.V x y)
  | _ => false

open Classical in
/-- The test on two consecutive letters of a tiling word: two colours respect the horizontal
constraints, and every pair with a separator passes. -/
noncomputable def hOK {C : Type} (T : TilingSystem C) :
    Option C × Option C → Bool
  | (some x, some y) => decide (T.H x y)
  | _ => true

/-- The word `D` over the colours and a separator writes a tiling of the grid of side `m`
whose bottom row starts with `u`: its rows one after another, each followed by the
separator. The first row has `m` colours, the word has `m * (m + 1)` letters, every letter
and the letter one row above it pass the vertical test, every two consecutive letters pass
the horizontal test, and the word starts with `u`. -/
def IsGrid {C : Type} (T : TilingSystem C) (m : ℕ) (u : List C)
    (D : List (Option C)) : Prop :=
  (D.takeWhile Option.isSome).length = m ∧ D.length = m * (m + 1) ∧
    (List.zip D (D.dropWhile Option.isSome).tail).all (vOK T) = true ∧
    (List.zip D D.tail).all (hOK T) = true ∧ u.map some <+: D

/-- The position of the cell in column `i ≤ m` and row `j < m` lies inside the word. -/
theorem cell_lt {m i j : ℕ} (hi : i ≤ m) (hj : j < m) :
    j * (m + 1) + i < m * (m + 1) := by
  have h : (j + 1) * (m + 1) ≤ m * (m + 1) := Nat.mul_le_mul_right _ hj
  rw [Nat.succ_mul] at h
  omega

/-- A word that writes a tiling gives a tiling. -/
theorem tiling_of_grid {C : Type} (T : TilingSystem C) (m : ℕ) (u : List C)
    (D : List (Option C)) (hm : 0 < m) (h : IsGrid T m u D) :
    ∃ t : ℕ → ℕ → C, T.Tiles m t ∧ Initial t u := by
  obtain ⟨hrow, hlen, hV, hH, hinit⟩ := h
  have hmm : m < m * (m + 1) := by
    have := cell_lt (le_refl m) hm
    omega
  obtain ⟨hsome, hnone⟩ := takeWhile_spec Option.isSome D m hrow
  have hcs : ∀ i, i < m → (D.getD i none).isSome = true := by
    intro i hi
    have hl : i < D.length := by omega
    rw [List.getD_eq_getElem _ _ hl]
    exact hsome i hi hl
  have hcm : (D.getD m none).isSome = false := by
    have hl : m < D.length := by omega
    rw [List.getD_eq_getElem _ _ hl]
    exact hnone hl
  rw [dropWhile_eq_drop, hrow, List.tail_drop, all_zip_drop (vOK T) none, hlen] at hV
  rw [← List.drop_one, all_zip_drop (hOK T) none, hlen] at hH
  have hcinit : ∀ i (hi : i < u.length), D.getD i none = some u[i] := by
    obtain ⟨R, rfl⟩ := hinit
    intro i hi
    rw [List.getD_append _ _ _ _ (by simpa using hi),
      List.getD_eq_getElem _ _ (by simpa using hi)]
    simp
  -- the separators stand exactly at the end of every row
  have hsep : ∀ j, j < m → ∀ i, i ≤ m →
      ((D.getD (j * (m + 1) + i) none).isSome = true ↔ i < m) := by
    intro j
    induction j with
    | zero =>
      intro _ i hi
      rw [Nat.zero_mul, Nat.zero_add]
      rcases Nat.lt_or_eq_of_le hi with h | rfl
      · exact ⟨fun _ => h, fun _ => hcs i h⟩
      · rw [hcm]
        simp
    | succ j ih =>
      intro hj i hi
      have hp : j * (m + 1) + i + (m + 1) < m * (m + 1) := by
        have := cell_lt hi hj
        rw [Nat.succ_mul] at this
        omega
      have hv := hV _ hp
      have he : (j + 1) * (m + 1) + i = j * (m + 1) + i + (m + 1) := by
        rw [Nat.succ_mul]
        omega
      rw [he, ← ih (by omega) i hi]
      revert hv
      cases D.getD (j * (m + 1) + i) none <;>
        cases D.getD (j * (m + 1) + i + (m + 1)) none <;> simp [vOK]
  obtain ⟨x, -⟩ := Option.isSome_iff_exists.1 (hcs 0 hm)
  refine ⟨fun i j => (D.getD (j * (m + 1) + i) none).getD x, ⟨fun i j hi hj => ?_,
    fun i j hi hj => ?_⟩, fun i hi => ?_⟩
  · have hp : j * (m + 1) + i + 1 < m * (m + 1) := cell_lt (i := i + 1) (by omega) hj
    have hh := hH _ hp
    have h₁ := (hsep j hj i (by omega)).2 (by omega)
    have h₂ := (hsep j hj (i + 1) (by omega)).2 hi
    rw [← Nat.add_assoc] at h₂
    change T.H ((D.getD (j * (m + 1) + i) none).getD x)
      ((D.getD (j * (m + 1) + (i + 1)) none).getD x)
    rw [← Nat.add_assoc]
    revert hh h₁ h₂
    cases D.getD (j * (m + 1) + i) none <;>
      cases D.getD (j * (m + 1) + i + 1) none <;> simp [hOK]
  · have hp : j * (m + 1) + i + (m + 1) < m * (m + 1) := by
      have := cell_lt (le_of_lt hi) hj
      rw [Nat.succ_mul] at this
      omega
    have hv := hV _ hp
    have h₁ := (hsep j (by omega) i (by omega)).2 hi
    have he : (j + 1) * (m + 1) + i = j * (m + 1) + i + (m + 1) := by
      rw [Nat.succ_mul]
      omega
    change T.V ((D.getD (j * (m + 1) + i) none).getD x)
      ((D.getD ((j + 1) * (m + 1) + i) none).getD x)
    rw [he]
    revert hv h₁
    cases D.getD (j * (m + 1) + i) none <;>
      cases D.getD (j * (m + 1) + i + (m + 1)) none <;> simp [vOK]
  · change (D.getD (0 * (m + 1) + i) none).getD x = u[i]
    rw [Nat.zero_mul, Nat.zero_add, hcinit i hi]
    rfl


/-- The word of a tiling of the grid of side `m`: its rows one after another, each followed
by the separator. -/
def gridWord {C : Type} (m : ℕ) (t : ℕ → ℕ → C) : List (Option C) :=
  (List.range (m * (m + 1))).map fun p =>
    if p % (m + 1) = m then none else some (t (p % (m + 1)) (p / (m + 1)))

/-- The letters of the word of a tiling. -/
theorem getD_gridWord {C : Type} (m : ℕ) (t : ℕ → ℕ → C) (p : ℕ)
    (hp : p < m * (m + 1)) :
    (gridWord m t).getD p none =
      if p % (m + 1) = m then none else some (t (p % (m + 1)) (p / (m + 1))) := by
  rw [List.getD_eq_getElem _ _ (by simpa [gridWord] using hp)]
  simp [gridWord]

/-- The word of a tiling whose bottom row starts with `u` writes such a tiling. -/
theorem grid_of_tiling {C : Type} (T : TilingSystem C) (m : ℕ) (u : List C)
    (t : ℕ → ℕ → C) (hu : u.length < m) (ht : T.Tiles m t) (hinit : Initial t u) :
    IsGrid T m u (gridWord m t) := by
  have hm : 0 < m := by omega
  have hlen : (gridWord m t).length = m * (m + 1) := by simp [gridWord]
  have hmm : m < m * (m + 1) := by
    have := cell_lt (le_refl m) hm
    omega
  have hrow : ((gridWord m t).takeWhile Option.isSome).length = m := by
    refine length_takeWhile_eq Option.isSome _ m (by rw [hlen]; exact hmm) (fun i hi => ?_) ?_
    · have h : i % (m + 1) = i := Nat.mod_eq_of_lt (by omega)
      have h' : i ≠ m := by omega
      simp [gridWord, h, h']
    · simp [gridWord, Nat.mod_eq_of_lt (Nat.lt_succ_self m)]
  refine ⟨hrow, hlen, ?_, ?_, ?_⟩
  · rw [dropWhile_eq_drop, hrow, List.tail_drop, all_zip_drop (vOK T) none, hlen]
    intro p hp
    rw [getD_gridWord m t p (by omega), getD_gridWord m t _ hp, Nat.add_mod_right,
      Nat.add_div_right _ (Nat.add_one_pos m)]
    by_cases h : p % (m + 1) = m
    · simp [h, vOK]
    · have hi : p % (m + 1) < m := by
        have := Nat.mod_lt p (Nat.add_one_pos m)
        omega
      have hj : (p + (m + 1)) / (m + 1) < m :=
        Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hp)
      rw [Nat.add_div_right _ (Nat.add_one_pos m)] at hj
      simpa [h, vOK] using ht.2 _ _ hi hj
  · rw [← List.drop_one, all_zip_drop (hOK T) none, hlen]
    intro p hp
    rw [getD_gridWord m t p (by omega), getD_gridWord m t _ hp]
    by_cases h : p % (m + 1) = m
    · simp [h, hOK]
    · have hlt := Nat.mod_lt p (Nat.add_one_pos m)
      have hdm := Nat.mod_add_div p (m + 1)
      obtain ⟨hd, hmod⟩ := (Nat.div_mod_unique (a := p + 1) (d := p / (m + 1))
        (c := p % (m + 1) + 1) (Nat.add_one_pos m)).2 ⟨by omega, by omega⟩
      rw [hd, hmod]
      by_cases h' : p % (m + 1) + 1 = m
      · simp [h, h', hOK]
      · have hj : p / (m + 1) < m :=
          Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
        simpa [h, h', hOK] using ht.1 _ _ (by omega) hj
  · rw [List.prefix_iff_eq_take]
    refine List.ext_getElem ?_ fun i h₁ h₂ => ?_
    · rw [List.length_take, List.length_map, hlen]
      omega
    · have hi : i < u.length := by simpa using h₁
      have h : i % (m + 1) = i := Nat.mod_eq_of_lt (by omega)
      have h' : i ≠ m := by omega
      have hd : i / (m + 1) = 0 := Nat.div_eq_of_lt (by omega)
      simp [gridWord, h, h', hd, hinit i hi]


/-! ### Certificates for bounded tiling problems -/

/-- The binary digits of a power of two. -/
theorem bits_two_pow (e : ℕ) :
    Nat.bits (2 ^ e) = List.replicate e false ++ [true] := by
  induction e with
  | zero => simp
  | succ e ih =>
    have h : 2 ^ (e + 1) = Nat.bit false (2 ^ e) := by
      rw [Nat.bit_false_apply, Nat.pow_succ, Nat.mul_comm]
    rw [h, Nat.bits_append_bit _ _ (fun h0 => absurd h0 (Nat.pos_of_ne_zero (by positivity)).ne'),
      ih, List.replicate_succ]
    rfl

/-- Writing a fixed word once for every letter of a word multiplies the lengths. -/
theorem length_flatMap_const {α β : Type} (l : List α) (v : List β) :
    (l.flatMap fun _ => v).length = l.length * v.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons, List.length_append, ih, List.length_cons, Nat.succ_mul, Nat.add_comm]

/-- Reading a binary word in blocks of `b` bits, each of which writes a letter. -/
def readBlocks {α : Type} (b : ℕ) (σ : List.Vector Bool b → α) (c : Word) :
    List α :=
  (blocksOfWidth b c).flatMap fun u => if hu : u.length = b then [σ ⟨u, hu⟩] else []

/-- Reading a binary word in blocks is computable in polynomial time. -/
theorem polyTime_readBlocks {α : Type} (b : ℕ) (σ : List.Vector Bool b → α) :
    PolyTime (readBlocks b σ) :=
  polyTime_flatMap_blocksOfWidth_vector b fun v => [σ v]

/-- If every letter is written by some block of `b` bits, then every word over the letters is
read from a binary word with `b` bits for every letter. -/
theorem exists_readBlocks {α : Type} (b : ℕ) (hb : b ≠ 0)
    (σ : List.Vector Bool b → α) (hσ : Function.Surjective σ) (D : List α) :
    ∃ c : Word, readBlocks b σ c = D ∧ c.length = D.length * b := by
  choose τ hτ using hσ
  refine ⟨(D.map fun x => (τ x).toList).flatten, ?_, ?_⟩
  · rw [readBlocks, blocksOfWidth_flatten hb _ (fun u hu => by
      obtain ⟨x, -, rfl⟩ := List.mem_map.1 hu
      exact (τ x).toList_length), List.flatMap_map]
    induction D with
    | nil => rfl
    | cons x D ih =>
      rw [List.flatMap_cons, ih, dif_pos (τ x).toList_length, List.Vector.mk_toList, hτ]
      rfl
  · induction D with
    | nil => simp
    | cons x D ih =>
      rw [List.map_cons, List.flatten_cons, List.length_append, ih, List.Vector.toList_length,
        List.length_cons, Nat.succ_mul, Nat.add_comm]

/-- The colours and the separator are written by blocks of bits. -/
theorem exists_surjective (k : ℕ) :
    ∃ σ : List.Vector Bool (k + 1) → Option (Fin k), Function.Surjective σ := by
  have hcard : Fintype.card (Option (Fin k)) ≤ Fintype.card (List.Vector Bool (k + 1)) := by
    rw [Fintype.card_option, Fintype.card_fin, card_vector, Fintype.card_bool]
    exact Nat.lt_two_pow_self.le
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hcard
  exact ⟨Function.invFun f, Function.invFun_surjective f.injective⟩

/-- The tests on a word `u` of colours, a tiling word `D` and the binary word `c` it is read
from: for the grid of side `2 ^ q(|u|)`, the five conditions on `D`, and that `c` has `b`
bits for every letter of `D`. -/
noncomputable def checks {k : ℕ} (T : TilingSystem (Fin k)) (q : Polynomial ℕ)
    (b : ℕ) (u : List (Fin k)) (D : List (Option (Fin k))) (c : Word) : Word :=
  [decide (Nat.bits (D.takeWhile Option.isSome).length =
      List.replicate (q.eval u.length) false ++ [true]),
    decide (D.length =
      ((D.takeWhile Option.isSome).flatMap fun _ => none :: D.takeWhile Option.isSome).length),
    (List.zip D (D.dropWhile Option.isSome).tail).all (vOK T),
    (List.zip D D.tail).all (hOK T),
    decide (u.map some <+: D),
    decide (c.length = (D.flatMap fun _ => List.replicate b true).length)]

/-- All tests succeed exactly if `D` writes a tiling of the grid of side `2 ^ q(|u|)` whose
bottom row starts with `u`, and `c` has `b` bits for every letter of `D`. -/
theorem checks_iff {k : ℕ} (T : TilingSystem (Fin k)) (q : Polynomial ℕ)
    (b : ℕ) (u : List (Fin k)) (D : List (Option (Fin k))) (c : Word) :
    (checks T q b u D c).all id = true ↔
      IsGrid T (2 ^ q.eval u.length) u D ∧ c.length = D.length * b := by
  simp only [checks, List.all_cons, List.all_nil, id, Bool.and_true, Bool.and_eq_true,
    decide_eq_true_eq, length_flatMap_const, List.length_cons, List.length_replicate,
    ← bits_two_pow, nat_bits_injective.eq_iff, IsGrid]
  constructor
  · rintro ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩
    exact ⟨⟨h₁, by rw [h₂, h₁], h₃, h₄, h₅⟩, h₆⟩
  · rintro ⟨⟨h₁, h₂, h₃, h₄, h₅⟩, h₆⟩
    exact ⟨h₁, by rw [h₂, h₁], h₃, h₄, h₅, h₆⟩


/-- The tests are computable in polynomial time, as a function of the pair of an input `w`
and a binary word `c`, for the word `r w` of colours and the tiling word read from `c`. -/
theorem polyTime_checks {k : ℕ} (T : TilingSystem (Fin k)) (q : Polynomial ℕ)
    (σ : List.Vector Bool (k + 1) → Option (Fin k)) {r : Word → List (Fin k)}
    (hr : PolyTime r) :
    PolyTime (fun z : Word => [(checks T q (k + 1) (r (pairFst z))
      (readBlocks (k + 1) σ (pairSnd z)) (pairSnd z)).all id]) := by
  have hC : PolyTime (fun z : Word => pairSnd z) := polyTime_pairSnd
  have hU : PolyTime (fun z : Word => r (pairFst z)) :=
    (PolyTimeBasics.polyTime_comp polyTime_pairFst hr :)
  have hD : PolyTime (fun z : Word => readBlocks (k + 1) σ (pairSnd z)) :=
    (PolyTimeBasics.polyTime_comp polyTime_pairSnd (polyTime_readBlocks (k + 1) σ) :)
  have hRow : PolyTime (fun z : Word =>
      (readBlocks (k + 1) σ (pairSnd z)).takeWhile Option.isSome) :=
    (PolyTimeBasics.polyTime_comp hD (polyTime_takeWhile Option.isSome) :)
  have hRest : PolyTime (fun z : Word =>
      ((readBlocks (k + 1) σ (pairSnd z)).dropWhile Option.isSome).tail) :=
    (PolyTimeBasics.polyTime_comp
      (PolyTimeBasics.polyTime_comp hD (polyTime_dropWhile Option.isSome)) polyTime_tail :)
  have hTail : PolyTime (fun z : Word => (readBlocks (k + 1) σ (pairSnd z)).tail) :=
    (PolyTimeBasics.polyTime_comp hD polyTime_tail :)
  have hInit : PolyTime (fun z : Word => (r (pairFst z)).map some) :=
    (PolyTimeBasics.polyTime_comp hU (PolyTimeBasics.polyTime_map some) :)
  have h₁ := polyTime_decide_eq (polyTime_bits_length_comp hRow)
    (polyTime_append_const (polyTime_replicate_eval_comp hU q false) [true])
  have h₂ := polyTime_decide_length_eq hD (polyTime_flatMap_const hRow (polyTime_cons none hRow))
  have h₃ : PolyTime (fun z : Word => [(List.zip (readBlocks (k + 1) σ (pairSnd z))
      ((readBlocks (k + 1) σ (pairSnd z)).dropWhile Option.isSome).tail).all (vOK T)]) :=
    (PolyTimeBasics.polyTime_comp (polyTime_zip hD hRest) (polyTime_all (vOK T)) :)
  have h₄ : PolyTime (fun z : Word => [(List.zip (readBlocks (k + 1) σ (pairSnd z))
      (readBlocks (k + 1) σ (pairSnd z)).tail).all (hOK T)]) :=
    (PolyTimeBasics.polyTime_comp (polyTime_zip hD hTail) (polyTime_all (hOK T)) :)
  have h₅ := polyTime_decide_prefix hInit hD
  have h₆ := polyTime_decide_length_eq hC
    (polyTime_flatMap_const hD (PolyTimeBasics.polyTime_const (List.replicate (k + 1) true)))
  exact (PolyTimeBasics.polyTime_comp (polyTime_append h₁ (polyTime_append h₂
    (polyTime_append h₃ (polyTime_append h₄ (polyTime_append h₅ h₆))))) (polyTime_all id) :)

/-- A language that reduces in polynomial time to a bounded tiling problem with grids of
side `2 ^ q(n)` is in `NExpTime`: a tiling of the grid is a certificate of exponential length
that is checked in polynomial time. -/
theorem nexptime_of_reduces_tiling {k : ℕ} (T : TilingSystem (Fin k))
    (q : Polynomial ℕ) (hq : ∀ n, n ≤ q.eval n) {A : Language}
    (h : Reduces A (BTP T fun n => 2 ^ q.eval n)) : A ∈ NEXPTIME := by
  obtain ⟨r, hr, hrA⟩ := h
  obtain ⟨σ, hσ⟩ := exists_surjective k
  obtain ⟨P, hP⟩ := PolyTimeBasics.polyTime_length_le hr
  have hV : ∀ w c : Word,
      (checks T q (k + 1) (r (pairFst (Lax434930.Certificates.pair w c)))
        (readBlocks (k + 1) σ (pairSnd (Lax434930.Certificates.pair w c)))
        (pairSnd (Lax434930.Certificates.pair w c))).all id = true ↔
      IsGrid T (2 ^ q.eval (r w).length) (r w) (readBlocks (k + 1) σ c) ∧
        c.length = (readBlocks (k + 1) σ c).length * (k + 1) := by
    intro w c
    rw [pairFst_pair, pairSnd_pair]
    exact checks_iff T q (k + 1) (r w) _ c
  have hA : A = {w : Word | ∃ c : Word,
      (checks T q (k + 1) (r (pairFst (Lax434930.Certificates.pair w c)))
        (readBlocks (k + 1) σ (pairSnd (Lax434930.Certificates.pair w c)))
        (pairSnd (Lax434930.Certificates.pair w c))).all id = true} := by
    ext w
    rw [hrA w]
    constructor
    · rintro ⟨hlt, t, ht, hinit⟩
      obtain ⟨c, hc, hcl⟩ := exists_readBlocks (k + 1) (Nat.succ_ne_zero k) σ hσ
        (gridWord (2 ^ q.eval (r w).length) t)
      refine ⟨c, (hV w c).2 ?_⟩
      rw [hc]
      exact ⟨grid_of_tiling T _ _ t hlt ht hinit, hcl⟩
    · rintro ⟨c, hc⟩
      obtain ⟨t, ht, hinit⟩ := tiling_of_grid T _ _ _ (Nat.pos_of_ne_zero (by positivity))
        ((hV w c).1 hc).1
      exact ⟨lt_of_le_of_lt (hq _) Nat.lt_two_pow_self, t, ht, hinit⟩
  rw [hA]
  refine TimeBridge.nexptime_of_verifier'
    (Polynomial.C 2 * q.comp P + Polynomial.C (k + 2)) _ (polyTime_checks T q σ hr)
    fun w c hc => ?_
  obtain ⟨⟨-, hlen, -⟩, hcl⟩ := (hV w c).1 hc
  have he : q.eval (r w).length ≤ q.eval (P.eval w.length) :=
    Lax434930Proofs.PolynomialComposition.eval_mono q (hP w)
  have h₁ : 2 ^ q.eval (r w).length ≤ 2 ^ q.eval (P.eval w.length) :=
    Nat.pow_le_pow_right (by omega) he
  have h₂ : 2 ^ q.eval (r w).length + 1 ≤ 2 ^ (q.eval (P.eval w.length) + 1) := by
    have : 0 < 2 ^ q.eval (P.eval w.length) := Nat.pos_of_ne_zero (by positivity)
    rw [Nat.pow_succ]
    omega
  have h₃ : k + 1 ≤ 2 ^ (k + 1) := Nat.lt_two_pow_self.le
  rw [hcl, hlen]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp]
  calc 2 ^ q.eval (r w).length * (2 ^ q.eval (r w).length + 1) * (k + 1)
      ≤ 2 ^ q.eval (P.eval w.length) * 2 ^ (q.eval (P.eval w.length) + 1) * 2 ^ (k + 1) :=
        Nat.mul_le_mul (Nat.mul_le_mul h₁ h₂) h₃
    _ = 2 ^ (2 * q.eval (P.eval w.length) + (k + 2)) := by
        rw [← Nat.pow_add, ← Nat.pow_add]
        congr 1
        omega

/-- `NExpTime` is closed under polynomial-time reductions: a language that reduces in
polynomial time to a language in `NExpTime` is in `NExpTime`. -/
theorem mem_NEXPTIME_of_reduces {A B : Language} (h : Reduces A B) (hB : B ∈ NEXPTIME) :
    A ∈ NEXPTIME := by
  obtain ⟨k, T, q, hq, hBT⟩ := TimeToTiling B hB
  exact nexptime_of_reduces_tiling T q hq (PolyTimeBasics.reduces_trans h hBT)

end Lax238815Proofs.NexptimeClosure
