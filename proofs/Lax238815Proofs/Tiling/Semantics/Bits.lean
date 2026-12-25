import Mathlib.Tactic

/-!
# Numbers and their binary digits

The arithmetic behind the sentence of a bounded tiling instance: a number below `2 ^ m` is
determined by its `m` binary digits, and the digits of the successor modulo `2 ^ m` are
described by the rule of the binary counter: a digit changes if and only if all lower digits
are one.
-/

namespace Lax238815Proofs.Tiling

open Classical in
/-- The number below `2 ^ m` whose `i`-th binary digit, for `i < m`, is one if and only if
`p i` holds. -/
noncomputable def num (p : ℕ → Prop) : ℕ → ℕ
  | 0 => 0
  | m + 1 => (if p m then 2 ^ m else 0) + num p m

/-- If `p m` holds, then the digit `m` of `num p (m + 1)` is one. -/
theorem num_succ_of_pos {p : ℕ → Prop} {m : ℕ} (h : p m) : num p (m + 1) = 2 ^ m + num p m := by
  simp [num, h]

/-- If `p m` does not hold, then the digit `m` of `num p (m + 1)` is zero. -/
theorem num_succ_of_neg {p : ℕ → Prop} {m : ℕ} (h : ¬ p m) : num p (m + 1) = num p m := by
  simp [num, h]

/-- The number `num p m` is below `2 ^ m`. -/
theorem num_lt (p : ℕ → Prop) (m : ℕ) : num p m < 2 ^ m := by
  induction m with
  | zero => simp [num]
  | succ m ih =>
    by_cases hp : p m
    · rw [num_succ_of_pos hp, pow_succ]; omega
    · rw [num_succ_of_neg hp, pow_succ]; omega

/-- The `i`-th digit of `num p m` is one if and only if `i < m` and `p i` holds. -/
theorem testBit_num (p : ℕ → Prop) (m i : ℕ) :
    (num p m).testBit i = true ↔ i < m ∧ p i := by
  induction m with
  | zero => simp [num]
  | succ m ih =>
    rcases lt_trichotomy i m with h | rfl | h
    · have : (num p (m + 1)).testBit i = (num p m).testBit i := by
        by_cases hp : p m
        · rw [num_succ_of_pos hp]; exact Nat.testBit_two_pow_add_gt h _
        · rw [num_succ_of_neg hp]
      rw [this, ih]
      constructor
      · exact fun ⟨_, hp⟩ => ⟨by omega, hp⟩
      · exact fun ⟨_, hp⟩ => ⟨h, hp⟩
    · have hlt := Nat.testBit_lt_two_pow (num_lt p i)
      by_cases hp : p i
      · simp [num_succ_of_pos hp, hp, Nat.testBit_two_pow_add_eq, hlt]
      · simp [num_succ_of_neg hp, hp, hlt]
    · have hlt : num p (m + 1) < 2 ^ i :=
        lt_of_lt_of_le (num_lt p (m + 1)) (Nat.pow_le_pow_right (by norm_num) h)
      simp [Nat.testBit_lt_two_pow hlt]
      omega

/-- Two numbers below `2 ^ m` with the same `m` lowest digits are equal. -/
theorem eq_of_testBit_lt {m u v : ℕ} (hu : u < 2 ^ m) (hv : v < 2 ^ m)
    (h : ∀ i < m, u.testBit i = v.testBit i) : u = v := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < m
  · exact h i hi
  · have hpow : 2 ^ m ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hu hpow),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hv hpow)]

/-- `num p m` is the number `u` below `2 ^ m` if and only if `p` describes the digits
of `u`. -/
theorem num_eq_iff {p : ℕ → Prop} {m u : ℕ} (hu : u < 2 ^ m) :
    num p m = u ↔ ∀ i < m, (p i ↔ u.testBit i = true) := by
  constructor
  · rintro rfl i hi
    rw [testBit_num]
    exact ⟨fun h => ⟨hi, h⟩, fun h => h.2⟩
  · intro h
    refine eq_of_testBit_lt (num_lt p m) hu fun i hi => ?_
    rw [Bool.eq_iff_iff, testBit_num, ← h i hi]
    exact ⟨fun h => h.2, fun h => ⟨hi, h⟩⟩

/-- The numbers `num p m` and `num q m` are equal if and only if `p` and `q` agree
below `m`. -/
theorem num_eq_num_iff {p q : ℕ → Prop} {m : ℕ} :
    num p m = num q m ↔ ∀ i < m, (p i ↔ q i) := by
  rw [num_eq_iff (num_lt q m)]
  refine forall₂_congr fun i hi => ?_
  rw [testBit_num]
  exact ⟨fun h => ⟨fun hp => (h.1 hp).2, fun hq => h.2 ⟨hi, hq⟩⟩,
    fun h => ⟨fun hp => ⟨hi, h.1 hp⟩, fun hq => h.2 hq.2⟩⟩

/-- The rule of the binary counter: the `i`-th digit of `u + 1` differs from that of `u`
if and only if all lower digits of `u` are one. -/
theorem testBit_succ_ne_iff (u i : ℕ) :
    ((u + 1).testBit i = true ↔ ¬ u.testBit i = true) ↔ ∀ j < i, u.testBit j = true := by
  induction i generalizing u with
  | zero =>
    simp only [Nat.testBit_zero, decide_eq_true_eq, not_lt_zero, IsEmpty.forall_iff,
      implies_true, iff_true]
    omega
  | succ i ih =>
    have hall : (∀ j < i + 1, u.testBit j = true) ↔
        u.testBit 0 = true ∧ ∀ j < i, (u / 2).testBit j = true := by
      constructor
      · intro h
        exact ⟨h 0 (by omega), fun j hj => by
          rw [← Nat.testBit_add_one]; exact h (j + 1) (by omega)⟩
      · rintro ⟨h0, h⟩ j hj
        cases j with
        | zero => exact h0
        | succ j => rw [Nat.testBit_add_one]; exact h j (by omega)
    rw [hall, Nat.testBit_add_one, Nat.testBit_add_one, Nat.testBit_zero]
    rcases Nat.even_or_odd' u with ⟨k, rfl | rfl⟩
    · have h1 : (2 * k + 1) / 2 = k := by omega
      have h2 : 2 * k / 2 = k := by omega
      rw [h1, h2]
      simp
    · have h1 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
      have h2 : (2 * k + 1) / 2 = k := by omega
      have h3 : (2 * k + 1) % 2 = 1 := by omega
      rw [h1, h2, ih k]
      simp [h3]

/-- For a number `v` below `2 ^ m` and any number `u`: the `m` lowest digits of `v` arise
from those of `u` by the rule of the binary counter if and only if `v` is `u + 1` modulo
`2 ^ m`. -/
theorem next_iff {m u v : ℕ} (hv : v < 2 ^ m) :
    (∀ i < m, ((v.testBit i = true ↔ ¬ u.testBit i = true) ↔ ∀ j < i, u.testBit j = true)) ↔
      v = (u + 1) % 2 ^ m := by
  have hmod : (u + 1) % 2 ^ m < 2 ^ m := Nat.mod_lt _ (by positivity)
  have hbit : ∀ i < m, ((u + 1) % 2 ^ m).testBit i = (u + 1).testBit i := by
    intro i hi
    simp [Nat.testBit_mod_two_pow, hi]
  constructor
  · intro h
    refine eq_of_testBit_lt hv hmod fun i hi => ?_
    rw [hbit i hi, Bool.eq_iff_iff]
    have h1 := h i hi
    have h2 := testBit_succ_ne_iff u i
    tauto
  · rintro rfl i hi
    rw [hbit i hi]
    exact testBit_succ_ne_iff u i

/-- A number below `2 ^ m` has all its `m` digits one if and only if it is `2 ^ m - 1`. -/
theorem all_ones_iff {m u : ℕ} (hu : u < 2 ^ m) :
    (∀ i < m, u.testBit i = true) ↔ u = 2 ^ m - 1 := by
  have hpos : 0 < 2 ^ m := by positivity
  constructor
  · intro h
    refine eq_of_testBit_lt hu (by omega) fun i hi => ?_
    rw [h i hi, Nat.testBit_two_pow_sub_one]
    simp [hi]
  · rintro rfl i hi
    simp [hi]

/-- A number below `2 ^ m` has all its `m` digits zero if and only if it is `0`. -/
theorem all_zeros_iff {m u : ℕ} (hu : u < 2 ^ m) :
    (∀ i < m, ¬ u.testBit i = true) ↔ u = 0 := by
  constructor
  · intro h
    refine eq_of_testBit_lt hu (by positivity) fun i hi => ?_
    simpa using h i hi
  · rintro rfl i _
    simp

end Lax238815Proofs.Tiling
