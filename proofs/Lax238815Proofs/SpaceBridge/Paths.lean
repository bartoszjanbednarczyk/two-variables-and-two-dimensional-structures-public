import Mathlib.Data.List.Chain
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Tactic.Ring

/-!
# Paths that end in the empty word, and their length

For a relation `R` on binary words, `Wins R k c` says that exactly `k` steps of `R` lead from
the word `c` to the empty word, and that no word reached before the last step is empty. This is
the acceptance condition of a nondeterministic procedure that keeps one word, replaces it by a
guessed word related to it, and accepts as soon as the guessed word is empty.

If `R` only relates words to words of length at most `g`, a path can be shortened to one
without repetitions, and there are fewer than `2 ^ (g + 1)` words of length at most `g`. Hence
`Wins R k c` for some `k` implies `Wins R k c` for some `k < 2 ^ (g + 1)` (`Wins.shorten`).
-/

namespace Lax238815Proofs.SpaceBridge

/-- `Wins R k c`: exactly `k` steps of the relation `R` lead from the word `c` to the empty
word, and no word reached before the last step is empty. -/
inductive Wins (R : List Bool → List Bool → Prop) : ℕ → List Bool → Prop
  /-- One step from `c` to the empty word. -/
  | last {c : List Bool} : R c [] → Wins R 1 c
  /-- One step from `c` to a nonempty word `y`, followed by `k` steps from `y`. -/
  | step {c y : List Bool} {k : ℕ} : R c y → y ≠ [] → Wins R k y → Wins R (k + 1) c

variable {R : List Bool → List Bool → Prop}

/-- A path of `k` steps to the empty word along a relation that only reaches words of length
at most `g` is a chain through `k - 1` nonempty words of length at most `g`. -/
lemma Wins.exists_chain {g : ℕ} (hR : ∀ c y, R c y → y.length ≤ g) {k : ℕ} {c : List Bool}
    (h : Wins R k c) :
    ∃ ys : List (List Bool), ys.length + 1 = k ∧ (∀ y ∈ ys, y ≠ [] ∧ y.length ≤ g) ∧
      List.IsChain R (c :: (ys ++ [[]])) := by
  induction h with
  | last h => exact ⟨[], rfl, by simp, by simpa using h⟩
  | @step c y k hr hy _ ih =>
    obtain ⟨ys, hk, hys, hch⟩ := ih
    refine ⟨y :: ys, by simp [hk], ?_, ?_⟩
    · intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact ⟨hy, hR _ _ hr⟩
      · exact hys z hz
    · rw [List.cons_append, List.isChain_cons_cons]
      exact ⟨hr, hch⟩

/-- A chain from `c` through nonempty words to the empty word is a path. -/
lemma wins_of_chain : ∀ (ys : List (List Bool)) (c : List Bool), (∀ y ∈ ys, y ≠ []) →
    List.IsChain R (c :: (ys ++ [[]])) → Wins R (ys.length + 1) c
  | [], c, _, h => .last (by simpa using h)
  | y :: ys, c, hy, h => by
    rw [List.cons_append, List.isChain_cons_cons] at h
    exact .step h.1 (hy y (by simp))
      (wins_of_chain ys y (fun z hz => hy z (by simp [hz])) h.2)

/-- A chain from `c` through the words `ys` to the empty word contains a chain from `c` to the
empty word through some of these words, without repetitions. -/
private lemma exists_nodup_chain : ∀ (ys : List (List Bool)) (c : List Bool),
    List.IsChain R (c :: (ys ++ [[]])) →
    ∃ zs : List (List Bool), zs.Nodup ∧ zs ⊆ ys ∧ List.IsChain R (c :: (zs ++ [[]]))
  | [], c, h => ⟨[], List.nodup_nil, by simp, h⟩
  | y :: ys, c, h => by
    rw [List.cons_append, List.isChain_cons_cons] at h
    obtain ⟨zs, hn, hsub, hch⟩ := exists_nodup_chain ys y h.2
    by_cases hy : y ∈ zs
    · obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hy
      refine ⟨y :: l₂, hn.sublist (List.sublist_append_right _ _), ?_, ?_⟩
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · simp
        · exact List.mem_cons_of_mem _ (hsub (by simp [hz]))
      · rw [List.cons_append, List.isChain_cons_cons]
        exact ⟨h.1, hch.suffix ⟨y :: l₁, by simp⟩⟩
    · refine ⟨y :: zs, List.nodup_cons.mpr ⟨hy, hn⟩, List.cons_subset_cons _ hsub, ?_⟩
      rw [List.cons_append, List.isChain_cons_cons]
      exact ⟨h.1, hch⟩

/-- A finite set that contains all binary words of length at most `g`. -/
private def shortWords : ℕ → Finset (List Bool)
  | 0 => {[]}
  | g + 1 => insert [] ((shortWords g).image (List.cons false) ∪
      (shortWords g).image (List.cons true))

/-- Every binary word of length at most `g` belongs to `shortWords g`. -/
private lemma mem_shortWords : ∀ {g : ℕ} {y : List Bool}, y.length ≤ g → y ∈ shortWords g
  | 0, y, h => by
    have : y = [] := List.length_eq_zero_iff.mp (by omega)
    simp [shortWords, this]
  | g + 1, [], _ => by simp [shortWords]
  | g + 1, b :: y, h => by
    have hy : y ∈ shortWords g := mem_shortWords (by simpa using h)
    cases b <;> simp [shortWords, hy]

/-- The set `shortWords g` has fewer than `2 ^ (g + 1)` elements. -/
private lemma card_shortWords_lt (g : ℕ) : (shortWords g).card < 2 ^ (g + 1) := by
  induction g with
  | zero => simp [shortWords]
  | succ g ih =>
    have h₁ := Finset.card_insert_le ([] : List Bool)
      ((shortWords g).image (List.cons false) ∪ (shortWords g).image (List.cons true))
    have h₂ := Finset.card_union_le ((shortWords g).image (List.cons false))
      ((shortWords g).image (List.cons true))
    have h₃ := Finset.card_image_le (s := shortWords g) (f := List.cons false)
    have h₄ := Finset.card_image_le (s := shortWords g) (f := List.cons true)
    have h₅ : 2 ^ (g + 1 + 1) = 2 * 2 ^ (g + 1) := by ring
    simp only [shortWords]
    omega

/-- A list without repetitions of nonempty binary words of length at most `g` has at most
`2 ^ (g + 1) - 2` entries. -/
private lemma length_add_two_le_of_nodup {g : ℕ} {ys : List (List Bool)} (hn : ys.Nodup)
    (h : ∀ y ∈ ys, y ≠ [] ∧ y.length ≤ g) : ys.length + 2 ≤ 2 ^ (g + 1) := by
  have hn' : (([] : List Bool) :: ys).Nodup :=
    List.nodup_cons.mpr ⟨fun hm => (h [] hm).1 rfl, hn⟩
  have hsub : (([] : List Bool) :: ys).toFinset ⊆ shortWords g := by
    intro y hy
    rcases List.mem_cons.mp (List.mem_toFinset.mp hy) with rfl | hy
    · exact mem_shortWords (Nat.zero_le _)
    · exact mem_shortWords (h y hy).2
  have hcard := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hn', List.length_cons] at hcard
  have := card_shortWords_lt g
  omega

/-- If the relation `R` only reaches words of length at most `g`, then a path from `c` to the
empty word can be replaced by one of fewer than `2 ^ (g + 1)` steps. -/
theorem Wins.shorten {g : ℕ} (hR : ∀ c y, R c y → y.length ≤ g) {k : ℕ} {c : List Bool}
    (h : Wins R k c) : ∃ k', k' < 2 ^ (g + 1) ∧ Wins R k' c := by
  obtain ⟨ys, -, hys, hch⟩ := h.exists_chain hR
  obtain ⟨zs, hn, hsub, hzs⟩ := exists_nodup_chain ys c hch
  have hzs' : ∀ y ∈ zs, y ≠ [] ∧ y.length ≤ g := fun y hy => hys y (hsub hy)
  have hlen := length_add_two_le_of_nodup hn hzs'
  exact ⟨zs.length + 1, by omega, wins_of_chain zs c (fun y hy => (hzs' y hy).1) hzs⟩

end Lax238815Proofs.SpaceBridge
