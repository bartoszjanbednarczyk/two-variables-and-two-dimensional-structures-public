import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic

/-!
# Polynomials and powers of two

Elementary inequalities used to show that a polynomial of exponentials is an exponential of
a polynomial.
-/

namespace Lax238815Proofs.TimeBridge

open Polynomial

/-- At a positive argument `x`, a polynomial `q` is at most `q(1) * x ^ deg q`. -/
theorem eval_le_pow (q : Polynomial ℕ) {x : ℕ} (hx : 1 ≤ x) :
    q.eval x ≤ q.eval 1 * x ^ q.natDegree := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  have hi' : i ≤ q.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [one_pow, mul_one]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hx hi')

/-- A polynomial of a power of two is at most a power of two with a linear exponent. -/
theorem eval_two_pow_le (q : Polynomial ℕ) (L : ℕ) :
    q.eval (2 ^ L) ≤ 2 ^ (q.eval 1 + L * q.natDegree) := by
  refine (eval_le_pow q (Nat.one_le_two_pow)).trans ?_
  rw [pow_add, ← pow_mul]
  exact Nat.mul_le_mul_right _ (Nat.lt_two_pow_self).le

/-- A sum of three powers of two is at most a power of two. -/
theorem three_pow_le (x y z : ℕ) : 2 ^ x + 2 ^ y + 2 ^ z ≤ 2 ^ (x + y + z + 2) := by
  have hx : 2 ^ x ≤ 2 ^ (x + y + z) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hy : 2 ^ y ≤ 2 ^ (x + y + z) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hz : 2 ^ z ≤ 2 ^ (x + y + z) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have : 2 ^ (x + y + z + 2) = 4 * 2 ^ (x + y + z) := by ring
  omega

/-- A number plus two powers of two is at most a power of two. -/
theorem add_two_pow_le (n a b : ℕ) : n + 2 ^ a + 2 ^ b ≤ 2 ^ (n + a + b + 2) :=
  (Nat.add_le_add_right (Nat.add_le_add_right (Nat.lt_two_pow_self).le _) _).trans
    (three_pow_le n a b)

end Lax238815Proofs.TimeBridge
