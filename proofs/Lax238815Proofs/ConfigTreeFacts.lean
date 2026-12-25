import Mathlib.Tactic
import Lax238815.ConfigurationTree
import Lax238815.PolynomialSize

/-!
# Binary values and cells of the configuration tree

Facts about the number `binValue l` written by a word `l` in binary, most significant bit
first, and about the cells of the `N`-configuration tree:

* `foldl_bin`, `binValue_cons`: the value of a word read from an arbitrary start value, and
  the value of a word with a further first bit;
* `binValue_lt`, `exists_word`, `binValue_inj`, `lex_iff`: a word of length `n` writes a
  number below `2^n`, every such number is written by a word of length `n`, and on words of
  the same length the value is injective and the lexicographic order is the order of the
  values;
* `position_lt`, `cell_ext`, `exists_cell`: the position of a cell is below `2^N`, a cell is
  determined by its configuration and its position, and every configuration has a cell of
  every position below `2^N`;
* `encoded_depth`, `encoded_position`: in the configuration tree, the bits `Dᵢ` and `Cᵢ` of a
  cell encode its depth and its position;
* `desc_iff`, `desc_trans`: `↓⁺` of the configuration tree, by configurations and positions,
  and its transitivity.
-/

namespace Lax238815Proofs.ConfigTreeFacts

open Lax238815.ConfigurationTree Lax238815.PolynomialSize

/-! ### Binary values of words -/

/-- The value of a binary word read from an arbitrary start value. -/
theorem foldl_bin (l : List Bool) (n : ℕ) :
    l.foldl (fun n b => 2 * n + b.toNat) n = n * 2 ^ l.length + binValue l := by
  induction l generalizing n with
  | nil => simp [binValue]
  | cons b l ih =>
    simp only [List.foldl_cons, List.length_cons, binValue]
    rw [ih (2 * n + b.toNat), ih (2 * 0 + b.toNat)]
    ring

/-- The value of a word, most significant bit first, splits at its first bit. -/
theorem binValue_cons (b : Bool) (l : List Bool) :
    binValue (b :: l) = b.toNat * 2 ^ l.length + binValue l := by
  rw [show binValue (b :: l) = l.foldl (fun n b => 2 * n + b.toNat) (2 * 0 + b.toNat) from rfl,
    foldl_bin]
  simp

/-- A word of length `n` writes a number below `2^n`. -/
theorem binValue_lt (l : List Bool) : binValue l < 2 ^ l.length := by
  induction l with
  | nil => simp [binValue]
  | cons b l ih =>
    rw [binValue_cons, List.length_cons, pow_succ]
    cases b <;> simp <;> omega

/-- Every number below `2^N` is written by a word of length `N`. -/
theorem exists_word (N : ℕ) :
    ∀ p < 2 ^ N, ∃ l : List Bool, l.length = N ∧ binValue l = p := by
  induction N with
  | zero =>
    intro p hp
    exact ⟨[], rfl, by simp [binValue]; omega⟩
  | succ N ih =>
    intro p hp
    by_cases h : p < 2 ^ N
    · obtain ⟨l, hl, hv⟩ := ih p h
      exact ⟨false :: l, by simp [hl], by rw [binValue_cons, hv]; simp⟩
    · obtain ⟨l, hl, hv⟩ := ih (p - 2 ^ N) (by rw [pow_succ] at hp; omega)
      exact ⟨true :: l, by simp [hl], by rw [binValue_cons, hv, hl]; simp; omega⟩

/-- Words of the same length that write the same number are equal. -/
theorem binValue_inj : ∀ l₁ l₂ : List Bool, l₁.length = l₂.length →
    binValue l₁ = binValue l₂ → l₁ = l₂ := by
  intro l₁
  induction l₁ with
  | nil =>
    intro l₂ hl _
    exact (List.length_eq_zero_iff.mp hl.symm).symm
  | cons b₁ t₁ ih =>
    intro l₂ hl hv
    cases l₂ with
    | nil => simp at hl
    | cons b₂ t₂ =>
      have hl' : t₁.length = t₂.length := by simpa using hl
      rw [binValue_cons, binValue_cons, hl'] at hv
      have h1 := binValue_lt t₁
      have h2 := binValue_lt t₂
      rw [hl'] at h1
      have h : b₁ = b₂ ∧ binValue t₁ = binValue t₂ := by
        cases b₁ <;> cases b₂ <;> simp at hv ⊢ <;> omega
      rw [h.1, ih t₂ hl' h.2]

/-- On words of the same length, the lexicographic order is the order of the numbers
written. -/
theorem lex_iff : ∀ l₁ l₂ : List Bool, l₁.length = l₂.length →
    (List.Lex (· < ·) l₁ l₂ ↔ binValue l₁ < binValue l₂) := by
  intro l₁
  induction l₁ with
  | nil =>
    intro l₂ hl
    have h2 : l₂ = [] := List.length_eq_zero_iff.mp hl.symm
    subst h2
    simp
  | cons b₁ t₁ ih =>
    intro l₂ hl
    cases l₂ with
    | nil => simp at hl
    | cons b₂ t₂ =>
      have hl' : t₁.length = t₂.length := by simpa using hl
      have h1 := binValue_lt t₁
      have h2 := binValue_lt t₂
      rw [hl'] at h1
      rw [List.cons_lex_cons_iff, ih t₂ hl', binValue_cons, binValue_cons, hl']
      cases b₁ <;> cases b₂ <;> simp [Bool.lt_iff] <;> omega

/-! ### Cells -/

/-- The position of a cell is below `2^N`. -/
theorem position_lt {N : ℕ} (c : Cell N) : c.position < 2 ^ N := by
  have h := binValue_lt c.w'
  rwa [c.hw'] at h

/-- A cell is determined by its configuration and its position. -/
theorem cell_ext {N : ℕ} (a b : Cell N) (hw : a.w = b.w)
    (hp : a.position = b.position) : a = b := by
  have hw' : a.w' = b.w' := binValue_inj a.w' b.w' (a.hw'.trans b.hw'.symm) hp
  cases a
  cases b
  simp only [Cell.mk.injEq]
  exact ⟨hw, hw'⟩

/-- Every configuration has a cell of every position below `2^N`. -/
theorem exists_cell {N : ℕ} (w : List Bool) (hw : w.length < 2 ^ N) (p : ℕ)
    (hp : p < 2 ^ N) : ∃ c : Cell N, c.w = w ∧ c.position = p := by
  obtain ⟨l, hl, hv⟩ := exists_word N p hp
  exact ⟨⟨w, l, hw, hl⟩, rfl, hv⟩

/-! ### The configuration tree -/

/-- In the configuration tree, the bits `Dᵢ` of a cell encode its depth. -/
theorem encoded_depth {N : ℕ} (c : Cell N) : Encoded N Name.D (configTree N) c c.depth :=
  ⟨c.hw, fun _ hi => ⟨fun h => h.2, fun h => ⟨hi, h⟩⟩⟩

/-- In the configuration tree, the bits `Cᵢ` of a cell encode its position. -/
theorem encoded_position {N : ℕ} (c : Cell N) :
    Encoded N Name.C (configTree N) c c.position :=
  ⟨position_lt c, fun _ hi => ⟨fun h => h.2, fun h => ⟨hi, h⟩⟩⟩

/-- `↓⁺` of the configuration tree, by configurations and positions. -/
theorem desc_iff {N : ℕ} (a b : Cell N) :
    (configTree N).rel .desc [a, b] ↔
      (a.w <+: b.w ∧ a.w ≠ b.w) ∨ (a.w = b.w ∧ a.position < b.position) := by
  have h := lex_iff a.w' b.w' (a.hw'.trans b.hw'.symm)
  show (a.w <+: b.w ∧ a.w ≠ b.w) ∨ (a.w = b.w ∧ List.Lex (· < ·) a.w' b.w') ↔ _
  rw [h]
  rfl

/-- `↓⁺` of the configuration tree is transitive. -/
theorem desc_trans {N : ℕ} {a b c : Cell N} (h1 : (configTree N).rel .desc [a, b])
    (h2 : (configTree N).rel .desc [b, c]) : (configTree N).rel .desc [a, c] := by
  rw [desc_iff] at *
  rcases h1 with ⟨hp, hne⟩ | ⟨he, hl⟩ <;> rcases h2 with ⟨hp', hne'⟩ | ⟨he', hl'⟩
  · refine Or.inl ⟨hp.trans hp', fun e => hne ?_⟩
    rw [← e] at hp'
    exact hp.eq_of_length (le_antisymm hp.length_le hp'.length_le)
  · rw [← he']
    exact Or.inl ⟨hp, hne⟩
  · rw [he]
    exact Or.inl ⟨hp', hne'⟩
  · exact Or.inr ⟨he.trans he', by omega⟩

end Lax238815Proofs.ConfigTreeFacts
