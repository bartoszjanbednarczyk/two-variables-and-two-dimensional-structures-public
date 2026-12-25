import Mathlib.Tactic
import Mathlib.Data.Nat.Bitwise
import Lax238815.PolynomialSize
import Lax238815Proofs.FormulaFacts

set_option linter.unusedVariables.analyzeTactics true

/-!
# The comparisons are quantifier-free and of polynomial size

The formulas for the comparisons `B(s) = ℓ`, `C(s) ≥ ℓ`, `B(s) = B(t)` and `B(t) = B(s) + 1` of
the numbers encoded by the bits `B₀, …, B_{N-1}` are quantifier-free, have size polynomial in
`N`, and express the comparisons. The paper states this without proof. It is a sentence of the
running text of Appendix B, followed by the formula for `C(y) = C(x) + 1`, which is
`valSucc N Name.C Term.x Term.y`. The evident argument: the formulas are Boolean combinations of
at most quadratically many atoms `Bᵢ(s)` and `Bᵢ(t)`, and they compare the two numbers bit by
bit, most significant bit first.
-/

namespace Lax238815Proofs

open Lax238815.Syntax Lax238815.Semantics Lax238815.ConfigurationTree
open Lax238815.TreeFormula Lax238815.PolynomialSize

namespace PolynomialSize

open Lax238815Proofs.FormulaFacts

/-- An equivalence of quantifier-free formulas is quantifier-free. -/
theorem quantifierFree_iff {ν κ : Type} {φ ψ : Formula ν κ} (hφ : φ.QuantifierFree)
    (hψ : ψ.QuantifierFree) : (Formula.iff φ ψ).QuantifierFree :=
  ⟨⟨hφ, hψ⟩, ⟨hψ, hφ⟩⟩

/-- The atom `P(t)` is quantifier-free. -/
theorem quantifierFree_unary {α : Type} (P : Name α) (t : Term Empty) :
    (unary P t).QuantifierFree :=
  trivial

/-- The literal `Bᵢ(t)` or `¬Bᵢ(t)` is quantifier-free. -/
theorem quantifierFree_bitLit {α : Type} (B : ℕ → Name α) (i : ℕ) (b : Bool) (t : Term Empty) :
    (bitLit B i b t).QuantifierFree := by
  cases b
  · exact quantifierFree_unary (B i) t
  · exact quantifierFree_unary (B i) t

/-- The first `m` literals of `B(t) = ℓ` form a quantifier-free formula. -/
theorem quantifierFree_prefix {α : Type} (N : ℕ) (B : ℕ → Name α) (ℓ m : ℕ) (t : Term Empty) :
    (Formula.bigAnd
      ((List.range m).map fun j => bitLit B j (msbBit N j ℓ) t)).QuantifierFree := by
  refine quantifierFree_bigAnd fun φ hφ => ?_
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hφ
  exact quantifierFree_bitLit B i _ t

/-- `B(t) ≥ ℓ` is quantifier-free. -/
theorem quantifierFree_valGe {α : Type} (N : ℕ) (B : ℕ → Name α) (ℓ : ℕ) (t : Term Empty) :
    (valGe N B ℓ t).QuantifierFree := by
  unfold valGe
  refine ⟨quantifierFree_prefix N B ℓ N t, quantifierFree_bigOr fun φ hφ => ?_⟩
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hφ
  exact ⟨quantifierFree_unary (B i) t, quantifierFree_prefix N B ℓ i t⟩

/-- `B(s) = B(t)` is quantifier-free. -/
theorem quantifierFree_valSame {α : Type} (N : ℕ) (B : ℕ → Name α) (s t : Term Empty) :
    (valSame N B s t).QuantifierFree := by
  unfold valSame
  refine quantifierFree_bigAnd fun φ hφ => ?_
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hφ
  exact quantifierFree_iff (quantifierFree_unary (B i) s) (quantifierFree_unary (B i) t)

/-- `B(t) = B(s) + 1` is quantifier-free. -/
theorem quantifierFree_valSucc {α : Type} (N : ℕ) (B : ℕ → Name α) (s t : Term Empty) :
    (valSucc N B s t).QuantifierFree := by
  unfold valSucc
  refine quantifierFree_bigOr fun φ hφ => ?_
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hφ
  refine ⟨⟨⟨quantifierFree_unary (B i) s, quantifierFree_unary (B i) t⟩,
    quantifierFree_bigAnd fun ψ hψ => ?_⟩, quantifierFree_bigAnd fun ψ hψ => ?_⟩
  · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hψ
    exact ⟨quantifierFree_unary (B j) s, quantifierFree_unary (B j) t⟩
  · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hψ
    exact quantifierFree_iff (quantifierFree_unary (B j) s) (quantifierFree_unary (B j) t)

/-- The literal `Bᵢ(t)` or `¬Bᵢ(t)` has size at most `3`. -/
theorem size_bitLit_le {α : Type} (B : ℕ → Name α) (i : ℕ) (b : Bool) (t : Term Empty) :
    (bitLit B i b t).size ≤ 3 := by
  cases b
  · exact le_of_eq rfl
  · exact Nat.le_succ 2

/-- `B(t) = ℓ` has size at most `1 + 4 * N`. -/
theorem size_valEq_le {α : Type} (N : ℕ) (B : ℕ → Name α) (ℓ : ℕ) (t : Term Empty) :
    (valEq N B ℓ t).size ≤ 1 + 4 * N := by
  have h := size_bigAnd_le (l := (List.range N).map fun i => bitLit B i (msbBit N i ℓ) t)
    (k := 3) (by
      intro φ hφ
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hφ
      exact size_bitLit_le B i _ t)
  rw [List.length_map, List.length_range] at h
  rw [valEq]
  omega

/-- `B(t) ≥ ℓ` has size at most `4 + 9 * N + 4 * N ^ 2`. -/
theorem size_valGe_le {α : Type} (N : ℕ) (B : ℕ → Name α) (ℓ : ℕ) (t : Term Empty) :
    (valGe N B ℓ t).size ≤ 4 + 9 * N + 4 * N ^ 2 := by
  have h1 := size_valEq_le N B ℓ t
  have h2 := size_bigOr_le
    (l := ((List.range N).filter fun i => !msbBit N i ℓ).map fun i =>
      Formula.and (unary (B i) t)
        (Formula.bigAnd ((List.range i).map fun j => bitLit B j (msbBit N j ℓ) t)))
    (k := 4 + 4 * N) (by
      intro φ hφ
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hφ
      have hiN : i < N := List.mem_range.1 (List.mem_filter.1 hi).1
      have h := size_bigAnd_le (l := (List.range i).map fun j => bitLit B j (msbBit N j ℓ) t)
        (k := 3) (by
          intro ψ hψ
          obtain ⟨j, -, rfl⟩ := List.mem_map.1 hψ
          exact size_bitLit_le B j _ t)
      rw [List.length_map, List.length_range] at h
      simp only [Formula.size, size_unary]
      omega)
  have h3 : ((List.range N).filter fun i => !msbBit N i ℓ).length ≤ N := by
    simpa using List.length_filter_le (fun i => !msbBit N i ℓ) (List.range N)
  rw [List.length_map] at h2
  have h4 := Nat.mul_le_mul_right (4 + 4 * N + 1) h3
  simp only [valGe, Formula.size]
  nlinarith

/-- `B(s) = B(t)` has size at most `1 + 14 * N`. -/
theorem size_valSame_le {α : Type} (N : ℕ) (B : ℕ → Name α) (s t : Term Empty) :
    (valSame N B s t).size ≤ 1 + 14 * N := by
  have h := size_bigAnd_le
    (l := (List.range N).map fun i => Formula.iff (unary (B i) s) (unary (B i) t))
    (k := 13) (by
      intro φ hφ
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hφ
      rw [size_iff, size_unary, size_unary])
  rw [List.length_map, List.length_range] at h
  rw [valSame]
  omega

/-- `B(t) = B(s) + 1` has size at most `2 + 11 * N + 21 * N ^ 2`. -/
theorem size_valSucc_le {α : Type} (N : ℕ) (B : ℕ → Name α) (s t : Term Empty) :
    (valSucc N B s t).size ≤ 2 + 11 * N + 21 * N ^ 2 := by
  have h := size_bigOr_le
    (l := (List.range N).map fun i =>
      Formula.and
        (.and
          (.and (.neg (unary (B i) s)) (unary (B i) t))
          (Formula.bigAnd (((List.range N).filter fun j => i < j).map fun j =>
            .and (unary (B j) s) (.neg (unary (B j) t)))))
        (Formula.bigAnd ((List.range i).map fun j =>
          Formula.iff (unary (B j) s) (unary (B j) t))))
    (k := 10 + 21 * N) (by
      intro φ hφ
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hφ
      have hiN : i < N := List.mem_range.1 hi
      have h1 := size_bigAnd_le
        (l := ((List.range N).filter fun j => i < j).map fun j =>
          Formula.and (unary (B j) s) (.neg (unary (B j) t)))
        (k := 6) (by
          intro ψ hψ
          obtain ⟨j, -, rfl⟩ := List.mem_map.1 hψ
          simp only [Formula.size, size_unary]
          omega)
      have h2 := size_bigAnd_le
        (l := (List.range i).map fun j => Formula.iff (unary (B j) s) (unary (B j) t))
        (k := 13) (by
          intro ψ hψ
          obtain ⟨j, -, rfl⟩ := List.mem_map.1 hψ
          rw [size_iff, size_unary, size_unary])
      have h3 : ((List.range N).filter fun j => i < j).length ≤ N := by
        simpa using List.length_filter_le (fun j => decide (i < j)) (List.range N)
      rw [List.length_map] at h1
      rw [List.length_map, List.length_range] at h2
      simp only [Formula.size, size_unary]
      omega)
  rw [List.length_map, List.length_range] at h
  rw [valSucc]
  nlinarith

/-- The truth of the literal for the bit `b`. -/
theorem sat_bitLit {α A : Type} {𝔅 : Struct (Name α) Empty A} {g : Var → A} (B : ℕ → Name α)
    (i : ℕ) (b : Bool) (t : Term Empty) :
    𝔅.Sat g (bitLit B i b t) ↔ (𝔅.rel (B i) [𝔅.val g t] ↔ b = true) := by
  cases b
  · simp [bitLit, Struct.Sat, sat_unary]
  · simp [bitLit, sat_unary]

/-- Two numbers below `2 ^ N` with the same `N` bits are equal. -/
theorem eq_of_msbBit_eq {N v w : ℕ} (hv : v < 2 ^ N) (hw : w < 2 ^ N)
    (h : ∀ i < N, msbBit N i v = msbBit N i w) : v = w := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < N
  · have := h (N - 1 - j) (by omega)
    simp only [msbBit] at this
    rwa [show N - 1 - (N - 1 - j) = j by omega] at this
  · have hN : 2 ^ N ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) (by omega)
    rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hv hN),
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hw hN)]

/-- Of two different numbers, the smaller one has `0` and the larger one has `1` at the most
significant bit where they differ. -/
theorem exists_testBit_of_lt {n m : ℕ} (h : n < m) :
    ∃ i, n.testBit i = false ∧ m.testBit i = true ∧ ∀ j, i < j → n.testBit j = m.testBit j := by
  have hx : n ^^^ m ≠ 0 := by
    intro h0
    exact absurd (Nat.xor_eq_zero_iff.1 h0) (by omega)
  obtain ⟨i, hi, hj⟩ := Nat.exists_most_significant_bit hx
  have hj' : ∀ j, i < j → n.testBit j = m.testBit j := by
    intro j hij
    have := hj j hij
    rw [Nat.testBit_xor] at this
    simpa using this
  rw [Nat.testBit_xor] at hi
  cases hn : n.testBit i <;> cases hm : m.testBit i
  · simp [hn, hm] at hi
  · exact ⟨i, hn, hm, hj'⟩
  · exact absurd (Nat.lt_of_testBit i hm hn fun j hij => (hj' j hij).symm) (by omega)
  · simp [hn, hm] at hi

/-- The order of two numbers below `2 ^ N` is decided at the first of their `N` bits where
they differ. -/
theorem lt_iff_msbBit {N ℓ v : ℕ} (hℓ : ℓ < 2 ^ N) (hv : v < 2 ^ N) :
    ℓ < v ↔ ∃ i < N, msbBit N i ℓ = false ∧ msbBit N i v = true ∧
      ∀ j < i, msbBit N j v = msbBit N j ℓ := by
  constructor
  · intro h
    obtain ⟨p, hp1, hp2, hp3⟩ := exists_testBit_of_lt h
    have hpN : p < N := by
      by_contra hpN
      have hN : 2 ^ N ≤ 2 ^ p := Nat.pow_le_pow_right (by omega) (by omega)
      rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hv hN)] at hp2
      exact absurd hp2 (by decide)
    refine ⟨N - 1 - p, by omega, ?_, ?_, ?_⟩
    · simp only [msbBit]
      rwa [show N - 1 - (N - 1 - p) = p by omega]
    · simp only [msbBit]
      rwa [show N - 1 - (N - 1 - p) = p by omega]
    · intro j hj
      simp only [msbBit]
      exact (hp3 (N - 1 - j) (by omega)).symm
  · rintro ⟨i, hi, h1, h2, h3⟩
    simp only [msbBit] at h1 h2 h3
    refine Nat.lt_of_testBit (N - 1 - i) h1 h2 fun q hq => ?_
    by_cases hqN : q < N
    · have := h3 (N - 1 - q) (by omega)
      rw [show N - 1 - (N - 1 - q) = q by omega] at this
      exact this.symm
    · have hN : 2 ^ N ≤ 2 ^ q := Nat.pow_le_pow_right (by omega) (by omega)
      rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hv hN),
        Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hℓ hN)]

/-- If `v` has `0` and `w` has `1` at the bit `p`, below it `v` has only `1`s and `w` only
`0`s, and above it they agree, then `w = v + 1`. -/
theorem succ_of_testBit (p : ℕ) : ∀ v w : ℕ, v.testBit p = false → w.testBit p = true →
    (∀ q < p, v.testBit q = true ∧ w.testBit q = false) →
    (∀ q, p < q → v.testBit q = w.testBit q) → w = v + 1 := by
  induction p with
  | zero =>
    intro v w hv hw _ hhigh
    have h2 : v / 2 = w / 2 := by
      apply Nat.eq_of_testBit_eq
      intro j
      rw [← Nat.testBit_add_one, ← Nat.testBit_add_one]
      exact hhigh (j + 1) (by omega)
    rw [Nat.testBit_zero] at hv hw
    have hv' : ¬ v % 2 = 1 := by simpa using hv
    have hw' : w % 2 = 1 := by simpa using hw
    omega
  | succ p ih =>
    intro v w hv hw hlow hhigh
    have h0 := hlow 0 (by omega)
    rw [Nat.testBit_zero, Nat.testBit_zero] at h0
    have hv' : v % 2 = 1 := by simpa using h0.1
    have hw' : ¬ w % 2 = 1 := by simpa using h0.2
    have h2 : w / 2 = v / 2 + 1 := by
      apply ih
      · rw [← Nat.testBit_add_one]
        exact hv
      · rw [← Nat.testBit_add_one]
        exact hw
      · intro q hq
        rw [← Nat.testBit_add_one, ← Nat.testBit_add_one]
        exact hlow (q + 1) (by omega)
      · intro q hq
        rw [← Nat.testBit_add_one, ← Nat.testBit_add_one]
        exact hhigh (q + 1) (by omega)
    omega

/-- The bits of `v + 1`: at the lowest bit `0` of `v` it has `1`, below it `v` has only `1`s
and `v + 1` only `0`s, and above it they agree. -/
theorem testBit_of_succ (v : ℕ) : ∃ p, v.testBit p = false ∧ (v + 1).testBit p = true ∧
    (∀ q < p, v.testBit q = true ∧ (v + 1).testBit q = false) ∧
    ∀ q, p < q → v.testBit q = (v + 1).testBit q := by
  induction v using Nat.strong_induction_on with
  | _ v ih =>
    by_cases hv : v % 2 = 1
    · obtain ⟨p, h1, h2, h3, h4⟩ := ih (v / 2) (by omega)
      have hs : (v + 1) / 2 = v / 2 + 1 := by omega
      refine ⟨p + 1, ?_, ?_, ?_, ?_⟩
      · rw [Nat.testBit_add_one]
        exact h1
      · rw [Nat.testBit_add_one, hs]
        exact h2
      · intro q hq
        cases q with
        | zero =>
          rw [Nat.testBit_zero, Nat.testBit_zero]
          refine ⟨by simpa using hv, ?_⟩
          have : ¬ (v + 1) % 2 = 1 := by omega
          simpa using this
        | succ q =>
          rw [Nat.testBit_add_one, Nat.testBit_add_one, hs]
          exact h3 q (by omega)
      · intro q hq
        cases q with
        | zero => omega
        | succ q =>
          rw [Nat.testBit_add_one, Nat.testBit_add_one, hs]
          exact h4 q (by omega)
    · refine ⟨0, ?_, ?_, ?_, ?_⟩
      · rw [Nat.testBit_zero]
        simpa using hv
      · rw [Nat.testBit_zero]
        have : (v + 1) % 2 = 1 := by omega
        simpa using this
      · intro q hq
        omega
      · intro q hq
        cases q with
        | zero => omega
        | succ q =>
          rw [Nat.testBit_add_one, Nat.testBit_add_one]
          rw [show (v + 1) / 2 = v / 2 by omega]

/-- For numbers below `2 ^ N`, `w = v + 1` if and only if, at some bit, `v` has `0` and `w`
has `1`, at the less significant bits `v` has only `1`s and `w` only `0`s, and at the more
significant bits they agree. -/
theorem succ_iff_msbBit {N v w : ℕ} (hv : v < 2 ^ N) (hw : w < 2 ^ N) :
    w = v + 1 ↔ ∃ i < N, msbBit N i v = false ∧ msbBit N i w = true ∧
      (∀ j, i < j → j < N → msbBit N j v = true ∧ msbBit N j w = false) ∧
      ∀ j < i, msbBit N j v = msbBit N j w := by
  constructor
  · rintro rfl
    obtain ⟨p, h1, h2, h3, h4⟩ := testBit_of_succ v
    have hpN : p < N := by
      by_contra hpN
      have hN : 2 ^ N ≤ 2 ^ p := Nat.pow_le_pow_right (by omega) (by omega)
      rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hw hN)] at h2
      exact absurd h2 (by decide)
    refine ⟨N - 1 - p, by omega, ?_, ?_, ?_, ?_⟩
    · simp only [msbBit]
      rwa [show N - 1 - (N - 1 - p) = p by omega]
    · simp only [msbBit]
      rwa [show N - 1 - (N - 1 - p) = p by omega]
    · intro j hj hjN
      simp only [msbBit]
      exact h3 (N - 1 - j) (by omega)
    · intro j hj
      simp only [msbBit]
      exact h4 (N - 1 - j) (by omega)
  · rintro ⟨i, hi, h1, h2, h3, h4⟩
    simp only [msbBit] at h1 h2 h3 h4
    refine succ_of_testBit (N - 1 - i) v w h1 h2 (fun q hq => ?_) fun q hq => ?_
    · have := h3 (N - 1 - q) (by omega) (by omega)
      rwa [show N - 1 - (N - 1 - q) = q by omega] at this
    · by_cases hqN : q < N
      · have := h4 (N - 1 - q) (by omega)
        rwa [show N - 1 - (N - 1 - q) = q by omega] at this
      · have hN : 2 ^ N ≤ 2 ^ q := Nat.pow_le_pow_right (by omega) (by omega)
        rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hv hN),
          Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hw hN)]

/-- The first `m` literals of `B(s) = ℓ` hold if and only if the number encoded at `s` and
`ℓ` agree on their first `m` bits. -/
theorem sat_prefix {α A : Type} {N : ℕ} {B : ℕ → Name α} {𝔅 : Struct (Name α) Empty A}
    {g : Var → A} {s : Term Empty} {v : ℕ} (hv : Encoded N B 𝔅 (𝔅.val g s) v) (ℓ m : ℕ)
    (hm : m ≤ N) :
    𝔅.Sat g (Formula.bigAnd ((List.range m).map fun j => bitLit B j (msbBit N j ℓ) s)) ↔
      ∀ j < m, msbBit N j v = msbBit N j ℓ := by
  rw [sat_bigAnd]
  constructor
  · intro h j hj
    have := h _ (List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩)
    rw [sat_bitLit, hv.2 j (by omega)] at this
    exact Bool.eq_iff_iff.2 this
  · intro h φ hφ
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hφ
    have hj' : j < m := List.mem_range.1 hj
    rw [sat_bitLit, hv.2 j (by omega), h j hj']

/-- `B(s) = ℓ` holds if and only if the number encoded at `s` is `ℓ`. -/
theorem sat_valEq {α A : Type} {N : ℕ} {B : ℕ → Name α} {𝔅 : Struct (Name α) Empty A}
    {g : Var → A} {s : Term Empty} {v : ℕ} (hv : Encoded N B 𝔅 (𝔅.val g s) v) (ℓ : ℕ)
    (hℓ : ℓ < 2 ^ N) : 𝔅.Sat g (valEq N B ℓ s) ↔ v = ℓ := by
  rw [valEq, sat_prefix hv ℓ N le_rfl]
  constructor
  · exact eq_of_msbBit_eq hv.1 hℓ
  · rintro rfl j _
    rfl

/-- `B(s) ≥ ℓ` holds if and only if the number encoded at `s` is at least `ℓ`. -/
theorem sat_valGe {α A : Type} {N : ℕ} {B : ℕ → Name α} {𝔅 : Struct (Name α) Empty A}
    {g : Var → A} {s : Term Empty} {v : ℕ} (hv : Encoded N B 𝔅 (𝔅.val g s) v) (ℓ : ℕ)
    (hℓ : ℓ < 2 ^ N) : 𝔅.Sat g (valGe N B ℓ s) ↔ ℓ ≤ v := by
  have hor : 𝔅.Sat g (valGe N B ℓ s) ↔ v = ℓ ∨ ℓ < v := by
    rw [valGe]
    refine or_congr (sat_valEq hv ℓ hℓ) ?_
    rw [sat_bigOr, lt_iff_msbBit hℓ hv.1]
    constructor
    · rintro ⟨φ, hφ, hsat⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hφ
      obtain ⟨hiN, hbit⟩ := List.mem_filter.1 hi
      have hiN' : i < N := List.mem_range.1 hiN
      obtain ⟨h1, h2⟩ := hsat
      rw [sat_unary, hv.2 i hiN'] at h1
      rw [sat_prefix hv ℓ i (by omega)] at h2
      exact ⟨i, hiN', by simpa using hbit, h1, h2⟩
    · rintro ⟨i, hiN, h1, h2, h3⟩
      refine ⟨_, List.mem_map.2 ⟨i, List.mem_filter.2 ⟨List.mem_range.2 hiN, by simp [h1]⟩,
        rfl⟩, ?_, ?_⟩
      · rw [sat_unary, hv.2 i hiN]
        exact h2
      · rw [sat_prefix hv ℓ i (by omega)]
        exact h3
  rw [hor]
  omega

/-- `B(s) = B(t)` holds if and only if the numbers encoded at `s` and `t` are equal. -/
theorem sat_valSame {α A : Type} {N : ℕ} {B : ℕ → Name α} {𝔅 : Struct (Name α) Empty A}
    {g : Var → A} {s t : Term Empty} {v w : ℕ} (hv : Encoded N B 𝔅 (𝔅.val g s) v)
    (hw : Encoded N B 𝔅 (𝔅.val g t) w) : 𝔅.Sat g (valSame N B s t) ↔ v = w := by
  rw [valSame, sat_bigAnd]
  constructor
  · intro h
    refine eq_of_msbBit_eq hv.1 hw.1 fun i hi => ?_
    have := h _ (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩)
    rw [sat_iff, sat_unary, sat_unary, hv.2 i hi, hw.2 i hi] at this
    exact Bool.eq_iff_iff.2 this
  · rintro rfl φ hφ
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hφ
    have hi' : i < N := List.mem_range.1 hi
    rw [sat_iff, sat_unary, sat_unary, hv.2 i hi', hw.2 i hi']

/-- `B(t) = B(s) + 1` holds if and only if the number encoded at `t` is the successor of the
number encoded at `s`. -/
theorem sat_valSucc {α A : Type} {N : ℕ} {B : ℕ → Name α} {𝔅 : Struct (Name α) Empty A}
    {g : Var → A} {s t : Term Empty} {v w : ℕ} (hv : Encoded N B 𝔅 (𝔅.val g s) v)
    (hw : Encoded N B 𝔅 (𝔅.val g t) w) : 𝔅.Sat g (valSucc N B s t) ↔ w = v + 1 := by
  rw [valSucc, sat_bigOr, succ_iff_msbBit hv.1 hw.1]
  constructor
  · rintro ⟨φ, hφ, hsat⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hφ
    have hiN : i < N := List.mem_range.1 hi
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hsat
    rw [sat_bigAnd] at h3 h4
    refine ⟨i, hiN, ?_, ?_, ?_, ?_⟩
    · have h1' : ¬ 𝔅.Sat g (unary (B i) s) := h1
      rw [sat_unary, hv.2 i hiN] at h1'
      simpa using h1'
    · rw [sat_unary, hw.2 i hiN] at h2
      exact h2
    · intro j hij hjN
      obtain ⟨h5, h6⟩ := h3 _ (List.mem_map.2 ⟨j, List.mem_filter.2
        ⟨List.mem_range.2 hjN, by simpa using hij⟩, rfl⟩)
      have h6' : ¬ 𝔅.Sat g (unary (B j) t) := h6
      rw [sat_unary, hv.2 j hjN] at h5
      rw [sat_unary, hw.2 j hjN] at h6'
      exact ⟨h5, by simpa using h6'⟩
    · intro j hji
      have := h4 _ (List.mem_map.2 ⟨j, List.mem_range.2 hji, rfl⟩)
      rw [sat_iff, sat_unary, sat_unary, hv.2 j (by omega), hw.2 j (by omega)] at this
      exact Bool.eq_iff_iff.2 this
  · rintro ⟨i, hiN, h1, h2, h3, h4⟩
    refine ⟨_, List.mem_map.2 ⟨i, List.mem_range.2 hiN, rfl⟩, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · show ¬ 𝔅.Sat g (unary (B i) s)
      rw [sat_unary, hv.2 i hiN, h1]
      decide
    · rw [sat_unary, hw.2 i hiN]
      exact h2
    · rw [sat_bigAnd]
      intro φ hφ
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hφ
      obtain ⟨hjN, hij⟩ := List.mem_filter.1 hj
      have hjN' : j < N := List.mem_range.1 hjN
      have hij' : i < j := by simpa using hij
      obtain ⟨h5, h6⟩ := h3 j hij' hjN'
      refine ⟨?_, ?_⟩
      · rw [sat_unary, hv.2 j hjN']
        exact h5
      · show ¬ 𝔅.Sat g (unary (B j) t)
        rw [sat_unary, hw.2 j hjN', h6]
        decide
    · rw [sat_bigAnd]
      intro φ hφ
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hφ
      have hji : j < i := List.mem_range.1 hj
      rw [sat_iff, sat_unary, sat_unary, hv.2 j (by omega), hw.2 j (by omega), h4 j hji]

end PolynomialSize

/-- Paper: "For fixed ℓ < 2^N, the comparisons D(x) = ℓ, C(x) = ℓ, C(x) ≥ ℓ, D(x) = D(y),
C(x) = C(y), D(y) = D(x) + 1 and C(y) = C(x) + 1 of the depths and positions encoded at x and
y (see Section 5) are expressible by quantifier-free formulæ"
The paper states this without proof.
Stated for every family `B` and every `ℓ`: the claim's restrictions `B = Name.D ∨ B = Name.C`
and `ℓ < 2 ^ N` are not needed.
Paper uses: none -/
theorem PolynomialSize.step1 {α : Type} (N : ℕ) (B : ℕ → Name α) (ℓ : ℕ) (s t : Term Empty) :
    (valEq N B ℓ s).QuantifierFree ∧
    (valGe N (Name.C : ℕ → Name α) ℓ s).QuantifierFree ∧
    (valSame N B s t).QuantifierFree ∧
    (valSucc N B s t).QuantifierFree := by
  exact ⟨PolynomialSize.quantifierFree_prefix N B ℓ N s,
    PolynomialSize.quantifierFree_valGe N Name.C ℓ s,
    PolynomialSize.quantifierFree_valSame N B s t,
    PolynomialSize.quantifierFree_valSucc N B s t⟩

/-- Paper: "For fixed ℓ < 2^N, the comparisons D(x) = ℓ, C(x) = ℓ, C(x) ≥ ℓ, D(x) = D(y),
C(x) = C(y), D(y) = D(x) + 1 and C(y) = C(x) + 1 of the depths and positions encoded at x and
y (see Section 5) are expressible by quantifier-free formulæ of size polynomial in N."
The paper states this without proof.
Stated for every family `B` and every `ℓ`: the claim's restrictions `B = Name.D ∨ B = Name.C`
and `ℓ < 2 ^ N` are not needed.
Paper uses: none -/
theorem PolynomialSize.step2 :
    ∃ c d : ℕ, ∀ {α : Type} (N : ℕ) (B : ℕ → Name α) (ℓ : ℕ) (s t : Term Empty),
      (valEq N B ℓ s).size ≤ c * (N + 1) ^ d ∧
      (valGe N (Name.C : ℕ → Name α) ℓ s).size ≤ c * (N + 1) ^ d ∧
      (valSame N B s t).size ≤ c * (N + 1) ^ d ∧
      (valSucc N B s t).size ≤ c * (N + 1) ^ d := by
  refine ⟨21, 2, fun {α} N B ℓ s t => ?_⟩
  have h1 := PolynomialSize.size_valEq_le N B ℓ s
  have h2 := PolynomialSize.size_valGe_le N (Name.C : ℕ → Name α) ℓ s
  have h3 := PolynomialSize.size_valSame_le N B s t
  have h4 := PolynomialSize.size_valSucc_le N B s t
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

/-- Paper: "For fixed ℓ < 2^N, the comparisons D(x) = ℓ, C(x) = ℓ, C(x) ≥ ℓ, D(x) = D(y),
C(x) = C(y), D(y) = D(x) + 1 and C(y) = C(x) + 1 of the depths and positions encoded at x and
y (see Section 5) are expressible"
The paper states this without proof.
Stated for every family `B`, the clause for `≥` included: the claim's restriction to `D` and
`C` is not needed; `ℓ < 2 ^ N` is kept where it is needed.
Paper uses: none -/
theorem PolynomialSize.step3 {α A : Type} (N : ℕ) (B : ℕ → Name α)
    (𝔅 : Struct (Name α) Empty A) (g : Var → A) (s t : Term Empty) (v w : ℕ)
    (hv : Encoded N B 𝔅 (𝔅.val g s) v) (hw : Encoded N B 𝔅 (𝔅.val g t) w) :
    (∀ ℓ < 2 ^ N, 𝔅.Sat g (valEq N B ℓ s) ↔ v = ℓ) ∧
    (∀ ℓ < 2 ^ N, 𝔅.Sat g (valGe N B ℓ s) ↔ ℓ ≤ v) ∧
    (𝔅.Sat g (valSame N B s t) ↔ v = w) ∧
    (𝔅.Sat g (valSucc N B s t) ↔ w = v + 1) := by
  exact ⟨fun ℓ hℓ => PolynomialSize.sat_valEq hv ℓ hℓ,
    fun ℓ hℓ => PolynomialSize.sat_valGe hv ℓ hℓ,
    PolynomialSize.sat_valSame hv hw, PolynomialSize.sat_valSucc hv hw⟩

/--
---
conclusion: Lax238815.PolynomialSize.comparisons_quantifier_free
---
The paper states this without proof.
The evident argument: the formulas are built from the atoms `Bᵢ(s)`, `Bᵢ(t)` and `⊤` by
Boolean connectives alone. The hypotheses `B = Name.D ∨ B = Name.C` and `ℓ < 2 ^ N` are not
needed.
-/
theorem PolynomialSize.comparisons_quantifier_free {α : Type} (N : ℕ) (B : ℕ → Name α)
    (_hB : B = Name.D ∨ B = Name.C) (ℓ : ℕ) (_hℓ : ℓ < 2 ^ N) (s t : Term Empty) :
    (valEq N B ℓ s).QuantifierFree ∧
    (valGe N (Name.C : ℕ → Name α) ℓ s).QuantifierFree ∧
    (valSame N B s t).QuantifierFree ∧
    (valSucc N B s t).QuantifierFree := by
  -- paper: "For fixed ℓ < 2^N, the comparisons D(x) = ℓ, C(x) = ℓ, C(x) ≥ ℓ, D(x) = D(y),
  -- C(x) = C(y), D(y) = D(x) + 1 and C(y) = C(x) + 1 of the depths and positions encoded at
  -- x and y (see Section 5) are expressible by quantifier-free formulæ"
  have h := Lax238815Proofs.PolynomialSize.step1 N B ℓ s t
  exact h

/--
---
conclusion: Lax238815.PolynomialSize.comparisons_size
---
The paper states this without proof.
The evident argument: each formula is a conjunction or a disjunction of at most `N + 1`
formulas, each of which has at most `N + 1` conjuncts of constant size. The hypotheses
`B = Name.D ∨ B = Name.C` and `ℓ < 2 ^ N` are not needed.
-/
theorem PolynomialSize.comparisons_size :
    ∃ c d : ℕ, ∀ {α : Type} (N : ℕ) (B : ℕ → Name α), B = Name.D ∨ B = Name.C →
      ∀ ℓ < 2 ^ N, ∀ s t : Term Empty,
        (valEq N B ℓ s).size ≤ c * (N + 1) ^ d ∧
        (valGe N (Name.C : ℕ → Name α) ℓ s).size ≤ c * (N + 1) ^ d ∧
        (valSame N B s t).size ≤ c * (N + 1) ^ d ∧
        (valSucc N B s t).size ≤ c * (N + 1) ^ d := by
  -- paper: "For fixed ℓ < 2^N, the comparisons D(x) = ℓ, C(x) = ℓ, C(x) ≥ ℓ, D(x) = D(y),
  -- C(x) = C(y), D(y) = D(x) + 1 and C(y) = C(x) + 1 of the depths and positions encoded at
  -- x and y (see Section 5) are expressible by quantifier-free formulæ of size polynomial
  -- in N."
  obtain ⟨c, d, h⟩ := Lax238815Proofs.PolynomialSize.step2
  -- the hypotheses B = D ∨ B = C and ℓ < 2^N are not needed
  exact ⟨c, d, fun N B _ ℓ _ s t => h N B ℓ s t⟩

/--
---
conclusion: Lax238815.PolynomialSize.comparisons_express
---
The paper states this without proof. It displays the formula for `C(y) = C(x) + 1`, which is
`valSucc N Name.C Term.x Term.y`, and does not show that it expresses the comparison.
The evident argument: the formulas compare the two encoded numbers bit by bit, most significant
bit first. The hypothesis `B = Name.D ∨ B = Name.C` and the premise `B = Name.C` of the second
clause are not needed.
-/
theorem PolynomialSize {α A : Type} (N : ℕ) (B : ℕ → Name α)
    (_hB : B = Name.D ∨ B = Name.C) (𝔅 : Struct (Name α) Empty A) (g : Var → A)
    (s t : Term Empty) (v w : ℕ)
    (hv : Encoded N B 𝔅 (𝔅.val g s) v) (hw : Encoded N B 𝔅 (𝔅.val g t) w) :
    (∀ ℓ < 2 ^ N, 𝔅.Sat g (valEq N B ℓ s) ↔ v = ℓ) ∧
    (B = Name.C → ∀ ℓ < 2 ^ N, 𝔅.Sat g (valGe N B ℓ s) ↔ ℓ ≤ v) ∧
    (𝔅.Sat g (valSame N B s t) ↔ v = w) ∧
    (𝔅.Sat g (valSucc N B s t) ↔ w = v + 1) := by
  -- paper: "For fixed ℓ < 2^N, the comparisons D(x) = ℓ, C(x) = ℓ, C(x) ≥ ℓ, D(x) = D(y),
  -- C(x) = C(y), D(y) = D(x) + 1 and C(y) = C(x) + 1 of the depths and positions encoded at
  -- x and y (see Section 5) are expressible"
  have h := Lax238815Proofs.PolynomialSize.step3 N B 𝔅 g s t v w hv hw
  -- the premise B = C of the second clause is not needed
  exact ⟨h.1, fun _ => h.2.1, h.2.2.1, h.2.2.2⟩

end Lax238815Proofs
