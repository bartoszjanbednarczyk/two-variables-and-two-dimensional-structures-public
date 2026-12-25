import Lax238815Proofs.Savitch.ExponentialConstructor
import Mathlib.Tactic

/-!
# A space-constructible bound above a given exponential bound

For every polynomial `p` there is a space-constructible bound `s` with
`2 ^ p(n) ≤ s(n)`, with `s` at least logarithmic, and such that every constant multiple of
`s ^ 2` is at most `2 ^ q(n)` for a polynomial `q`. The bound is
`s(n) = 2 ^ (p(n) + 2 * n + 1) + 1`, obtained from the polynomial `p + X` of positive degree.
-/

namespace Lax238815Proofs.Savitch.ExponentialBound

open Lax434930.SpaceBounds
open Lax434930Proofs.SavitchDefinitions.SpaceConstructibility
open Lax238815Proofs.Savitch.ExponentialConstructor

/-- The polynomial `p + X` has positive degree. -/
lemma natDegree_add_X_pos (p : Polynomial ℕ) : 0 < (p + Polynomial.X).natDegree := by
  apply Polynomial.le_natDegree_of_ne_zero
  simp

/-- A constant multiple of the square of `2 ^ L + 1` is at most `2 ^ (c + 2 * (L + 1))`. -/
lemma square_bound (c L : ℕ) : c * (2 ^ L + 1) ^ 2 ≤ 2 ^ (c + 2 * (L + 1)) := by
  have h₁ : 2 ^ L + 1 ≤ 2 ^ (L + 1) := by
    have := Nat.one_le_two_pow (n := L)
    rw [pow_succ]
    omega
  have h₂ : c ≤ 2 ^ c := Nat.lt_two_pow_self.le
  calc c * (2 ^ L + 1) ^ 2 ≤ 2 ^ c * (2 ^ (L + 1)) ^ 2 :=
        Nat.mul_le_mul h₂ (Nat.pow_le_pow_left h₁ 2)
    _ = 2 ^ (c + 2 * (L + 1)) := by ring

/-- Above every bound `2 ^ p(n)` with `p` a polynomial there is a space-constructible bound
`s` that is at least logarithmic and such that, for every constant `c`, the bound
`c * s(n) ^ 2` is at most `2 ^ q(n)` for some polynomial `q`. -/
theorem exists_constructible (p : Polynomial ℕ) :
    ∃ s : ℕ → ℕ, Constructible s ∧ (∀ n, 2 ^ p.eval n ≤ s n) ∧ (∀ n, logSpace n ≤ s n) ∧
      ∀ c : ℕ, ∃ q : Polynomial ℕ, ∀ n, c * s n ^ 2 ≤ 2 ^ q.eval n := by
  refine ⟨fun n => 2 ^ ((p + Polynomial.X).eval n + n + 1) + 1,
    exponential_constructible _ (natDegree_add_X_pos p), ?_, ?_, ?_⟩
  · intro n
    have h : 2 ^ p.eval n ≤ 2 ^ ((p + Polynomial.X).eval n + n + 1) :=
      Nat.pow_le_pow_right (by norm_num) (by simp; omega)
    exact h.trans (Nat.le_succ _)
  · intro n
    have h₁ := Nat.log_le_self 2 (n + 2)
    have h₂ := Nat.lt_two_pow_self (n := (p + Polynomial.X).eval n + n + 1)
    dsimp only [logSpace]
    omega
  · intro c
    refine ⟨Polynomial.C c + Polynomial.C 2 *
      (p + Polynomial.X + Polynomial.X + Polynomial.C 2), fun n => ?_⟩
    have h := square_bound c ((p + Polynomial.X).eval n + n + 1)
    have he : (Polynomial.C c + Polynomial.C 2 *
        (p + Polynomial.X + Polynomial.X + Polynomial.C 2)).eval n =
        c + 2 * ((p + Polynomial.X).eval n + n + 1 + 1) := by
      simp
    rw [he]
    exact h

end Lax238815Proofs.Savitch.ExponentialBound
