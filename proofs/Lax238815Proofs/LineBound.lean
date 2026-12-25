import Mathlib.Tactic
import Lax238815.LineBound
import Lax238815.TypeCount

set_option linter.unusedVariables.analyzeTactics true

/-!
# The bound on the size of lines

For a sentence `φ` in Scott normal form with `m` existential conjuncts, the numbers
`M = 2m(m+1)|α_φ| + 1` and `L = 3 + m + 4(m+1)|α_φ| + 2(m+1)|α_φ|M` are at most
`2 ^ (c * |φ|)`, for a constant `c` chosen before the sentence. The paper states this in
the sentence that defines `M` and `L`, without a proof. The evident argument: both are
polynomials in `m` and `|α_φ|`, the number `m` is at most `|φ|`, and `|α_φ|` is
exponential in `|φ|` by the count of types in the preliminaries.
-/

namespace Lax238815Proofs

open Lax238815.Syntax Lax238815.Types Lax238815.ScottNormalForm
open Lax238815.ProcessingLine Lax238815.LineBound

namespace LineBound

variable {ν κ : Type}

/-- A conjunction of `n` formulas has size at least `n + 1`. -/
theorem length_lt_bigAnd_size (l : List (Formula ν κ)) :
    l.length + 1 ≤ (Formula.bigAnd l).size := by
  induction l with
  | nil => simp [Formula.bigAnd, Formula.size]
  | cons φ l ih => simp only [Formula.bigAnd, Formula.size, List.length_cons]; omega

/-- The sentence `scott χ χs` with `m` existential conjuncts has size at least `m + 1`. -/
theorem conjuncts_lt_size {m : ℕ} (χ : Formula ν κ) (χs : Fin m → Formula ν κ) :
    m + 1 ≤ (scott χ χs).size := by
  have h := length_lt_bigAnd_size (List.ofFn fun i =>
    Formula.all Var.x (Formula.ex Var.y
      (Formula.and (Formula.neg (Formula.eq Term.x Term.y)) (χs i))))
  rw [List.length_ofFn] at h
  simp only [scott, Formula.size]
  omega

/-- The set of the distinguished symbols of Section 6 is finite. -/
theorem finite_O : O.Finite := by
  unfold O
  exact Set.toFinite _

/-- If `m + 1 ≤ P`, `A ≤ Q`, `2 ≤ P` and `1 ≤ Q`, then `2m(m+1)A + 1 ≤ P⁴Q`. -/
theorem boundM_arith {m A P Q : ℕ} (hm : m + 1 ≤ P) (hA : A ≤ Q) (hP : 2 ≤ P)
    (hQ : 1 ≤ Q) : 2 * m * (m + 1) * A + 1 ≤ P ^ 4 * Q := by
  have h1 : 2 * m * (m + 1) * A ≤ 2 * P * P * Q := by
    gcongr
    omega
  have h1' : 2 * P * P * Q = 2 * (P * P * Q) := by ring
  have h4 : 4 ≤ P * P := Nat.mul_le_mul hP hP
  have hX : 1 ≤ P * P * Q := Nat.mul_pos (by omega) hQ
  have h2 : 4 * (P * P * Q) ≤ P * P * (P * P * Q) := Nat.mul_le_mul_right _ h4
  have h3 : P ^ 4 * Q = P * P * (P * P * Q) := by ring
  rw [h3]
  rw [h1'] at h1
  generalize P * P * (P * P * Q) = Z at h2 ⊢
  generalize P * P * Q = X at h1 h2 hX
  omega

/-- If `m + 1 ≤ P`, `A ≤ Q`, `M ≤ P⁴Q`, `2 ≤ P` and `1 ≤ Q`, then
`3 + m + 4(m+1)A + 2(m+1)AM ≤ P⁸Q²`. -/
theorem boundL_arith {m A M P Q : ℕ} (hm : m + 1 ≤ P) (hA : A ≤ Q) (hM : M ≤ P ^ 4 * Q)
    (hP : 2 ≤ P) (hQ : 1 ≤ Q) :
    3 + m + 4 * (m + 1) * A + 2 * (m + 1) * A * M ≤ P ^ 8 * Q ^ 2 := by
  have h1 : 4 * (m + 1) * A ≤ 4 * P * Q := by
    gcongr
  have h2 : 2 * (m + 1) * A * M ≤ 2 * P * Q * (P ^ 4 * Q) := by
    gcongr
  have hP5 : P ≤ P ^ 5 := Nat.le_self_pow (by omega) P
  have hQ2 : 1 ≤ Q ^ 2 := Nat.one_le_pow _ _ hQ
  have hQQ : Q ≤ Q ^ 2 := Nat.le_self_pow (by omega) Q
  have hY : P ≤ P ^ 5 * Q ^ 2 := le_trans hP5 (Nat.le_mul_of_pos_right _ hQ2)
  have h3 : 4 * P * Q ≤ 2 * (P ^ 5 * Q ^ 2) := by
    have h8 : 2 * P ≤ P ^ 5 := by
      have : P ^ 5 = P * P * (P * P * P) := by ring
      have h4 : 4 ≤ P * P := Nat.mul_le_mul hP hP
      have h44 : 2 * P ≤ P * P * P := by nlinarith
      nlinarith
    calc 4 * P * Q = 2 * (2 * P * Q) := by ring
      _ ≤ 2 * (P ^ 5 * Q ^ 2) := by gcongr
  have h5 : 2 * P * Q * (P ^ 4 * Q) = 2 * (P ^ 5 * Q ^ 2) := by ring
  have h8 : 8 ≤ P ^ 3 := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ P ^ 3 := Nat.pow_le_pow_left hP 3
  have h6 : 8 * (P ^ 5 * Q ^ 2) ≤ P ^ 3 * (P ^ 5 * Q ^ 2) := Nat.mul_le_mul_right _ h8
  have h7 : P ^ 8 * Q ^ 2 = P ^ 3 * (P ^ 5 * Q ^ 2) := by ring
  rw [h7]
  rw [h5] at h2
  generalize P ^ 3 * (P ^ 5 * Q ^ 2) = Z at h6 ⊢
  generalize P ^ 5 * Q ^ 2 = Y at h2 h3 h6 hY
  omega

end LineBound

/-- The numbers `M` and `L` of a sentence in Scott normal form are at most `2 ^ (c * |φ|)`,
for a constant `c` chosen before the sentence and its signature.

Paper: "Put $\rmM \deff 2m(m{+}1)|\tpone{\varphi}| + 1$ and
$\rmL \deff 3 + m + 4(m{+}1)|\tpone{\varphi}| + 2(m{+}1)|\tpone{\varphi}|\rmM$,
both in~$2^{O(|\varphi|)}$."
The paper states this without proof.
The evident argument: both are polynomials in `m` and `|α_φ|`, where `m` is at most `|φ|`
and `|α_φ|` is exponential in `|φ|` by the count of `1`-types of the preliminaries.
The `Paper uses` entry is a reading: the paper's sentence cites nothing.
Paper uses: Lax238815.TypeCount.type_count -/
theorem LineBound.step1 : ∃ c : ℕ, ∀ {ν κ : Type} {m : ℕ} (χ : Formula ν κ)
    (χs : Fin m → Formula ν κ), IsNormalForm O χ χs →
      boundM χ χs ≤ 2 ^ (c * (scott χ χs).size) ∧
      boundL χ χs ≤ 2 ^ (c * (scott χ χs).size) := by
  obtain ⟨c₀, hc₀⟩ := Lax238815.TypeCount.type_count O LineBound.finite_O
  refine ⟨2 * c₀ + 8, ?_⟩
  intro ν κ m χ χs h
  have hA : (oneTypes O (scott χ χs)).ncard ≤ 2 ^ (c₀ * (scott χ χs).size) :=
    (hc₀ (scott χ χs) ⟨m, χ, χs, h, rfl⟩).2.1
  have hm : m + 1 ≤ (scott χ χs).size := LineBound.conjuncts_lt_size χ χs
  have hmP : m + 1 ≤ 2 ^ (scott χ χs).size :=
    le_trans hm (Nat.lt_two_pow_self).le
  have hP : 2 ≤ 2 ^ (scott χ χs).size := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (scott χ χs).size := Nat.pow_le_pow_right Nat.two_pos (by omega)
  have hQ : 1 ≤ 2 ^ (c₀ * (scott χ χs).size) := Nat.one_le_two_pow
  have hpow : 2 ^ ((2 * c₀ + 8) * (scott χ χs).size) =
      (2 ^ (scott χ χs).size) ^ 8 * (2 ^ (c₀ * (scott χ χs).size)) ^ 2 := by
    rw [← pow_mul, ← pow_mul, ← pow_add]
    congr 1
    ring
  have hM : boundM χ χs ≤ (2 ^ (scott χ χs).size) ^ 4 * 2 ^ (c₀ * (scott χ χs).size) :=
    LineBound.boundM_arith hmP hA hP hQ
  have hL : boundL χ χs ≤
      (2 ^ (scott χ χs).size) ^ 8 * (2 ^ (c₀ * (scott χ χs).size)) ^ 2 :=
    LineBound.boundL_arith hmP hA hM hP hQ
  have hML : (2 ^ (scott χ χs).size) ^ 4 * 2 ^ (c₀ * (scott χ χs).size) ≤
      (2 ^ (scott χ χs).size) ^ 8 * (2 ^ (c₀ * (scott χ χs).size)) ^ 2 := by
    apply Nat.mul_le_mul
    · exact Nat.pow_le_pow_right (by omega) (by norm_num)
    · exact Nat.le_self_pow (by norm_num) _
  rw [hpow]
  exact ⟨le_trans hM hML, hL⟩

/--
---
conclusion: Lax238815.LineBound.bound_exponential
assumptions:
  - Lax238815.TypeCount.type_count
---
The paper states the bound without a proof, in the sentence that defines `M` and `L`. The
evident argument: both are polynomials in `m` and `|α_φ|`, where `m` is at most `|φ|` and
`|α_φ|` is exponential in `|φ|`.
-/
theorem LineBound : ∃ c : ℕ, ∀ {ν κ : Type} {m : ℕ} (χ : Formula ν κ)
    (χs : Fin m → Formula ν κ), IsNormalForm O χ χs →
      boundM χ χs ≤ 2 ^ (c * (scott χ χs).size) ∧
      boundL χ χs ≤ 2 ^ (c * (scott χ χs).size) := by
  -- paper: "Put M ≔ 2m(m+1)|α_φ| + 1 and L ≔ 3 + m + 4(m+1)|α_φ| + 2(m+1)|α_φ|M,
  -- both in 2^{O(|φ|)}."
  have h := Lax238815Proofs.LineBound.step1
  exact h

end Lax238815Proofs
