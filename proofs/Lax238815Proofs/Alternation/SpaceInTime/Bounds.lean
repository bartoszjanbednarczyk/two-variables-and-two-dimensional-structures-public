import Lax238815Proofs.Alternation.SpaceInTime.Cells
import Lax434930Proofs.SavitchDefinitions.BoundedConfigurations
import Lax434930Proofs.SavitchProofs.ConfigCount
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Tactic

/-!
# The step bounds of the simulation and their arithmetic

The time of the simulating machine on an input of length `n ≥ 2` is the sum of three bounds:
`2n + 5` for the first sweep, `layoutBound` for laying out a region of `L` cells, and
`coreBound` for the initialisation and the midpoint recursion on a region of `L` cells. This
file defines the bounds and proves the inequalities of natural numbers that the main theorem
needs: the sum is at most `2 ^ (n ^ k)` for an explicit exponent `k`; the region is long enough
for a space bound `2 ^ q(n)` with a polynomial `q`; and the counter is large enough to count
all configurations.
-/

namespace Lax238815Proofs.Alternation.SpaceInTime

open Lax434930.SpaceMachines Lax434930.PolynomialTime
open Lax434930Proofs.SavitchDefinitions.BoundedConfigurations

/-- The bound on the number of steps of the layout routine on inputs of length `n`. -/
def layoutBound (p : Params) (n : ℕ) : ℕ :=
  8 * (p.deg + 1) * regionLength p n ^ 2

/-- The bound on the number of steps of the initialisation and the midpoint recursion on a
region of `L` cells: three round trips, and four round trips for every unit of the counter,
which starts at `p.digit * L`, and two more at the end. -/
def coreBound (p : Params) (L : ℕ) : ℕ :=
  (4 * (p.digit * L) + 5) * (2 * L + 5)

/-- The exponent `k` for which the machine works in time `2 ^ (n ^ k)`. -/
def clockExp (p : Params) : ℕ :=
  10 * p.deg + 16 * p.digit + 2 * p.reps + 20

/-- The exponent of the time bound is positive. -/
theorem one_le_clockExp (p : Params) : 1 ≤ clockExp p := by
  unfold clockExp
  omega

/-- The region is at least as long as the input with its two endmarkers. -/
theorem le_regionLength (p : Params) (n : ℕ) : n + 2 ≤ regionLength p n :=
  Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (by positivity))

/-- A sweep over a region of `n` cells that ends by halting fits into the time bound. -/
theorem succ_le_two_pow_pow (n k : ℕ) (hk : 1 ≤ k) : n + 1 ≤ 2 ^ (n ^ k) :=
  calc n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
    _ ≤ 2 ^ (n ^ k) := Nat.pow_le_pow_right (by norm_num) (Nat.le_self_pow (by omega) n)

/-- The time bound `2 ^ (n ^ k)` is monotone in `n`. -/
theorem monotone_two_pow_pow (k : ℕ) : Monotone fun n : ℕ => 2 ^ (n ^ k) := by
  intro a b h
  exact Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_left h k)

/-- For `n ≥ 2`, every number is at most the power of `n` with this exponent. -/
theorem le_pow_self_of_two_le (n m : ℕ) (hn : 2 ≤ n) : m ≤ n ^ m :=
  calc m ≤ 2 ^ m := Nat.lt_two_pow_self.le
    _ ≤ n ^ m := Nat.pow_le_pow_left hn m

/-- For `n ≥ 2`, the number `n + 2` is at most `2 ^ n`. -/
theorem add_two_le_two_pow (n : ℕ) (hn : 2 ≤ n) : n + 2 ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    rw [pow_succ]
    omega

/-- On inputs of length at least two, the first sweep, the layout and the core of the
simulation together take at most `2 ^ (n ^ k)` steps. -/
theorem clock_le (p : Params) (n : ℕ) (hn : 2 ≤ n) :
    2 * n + 5 + (layoutBound p n + coreBound p (regionLength p n)) ≤ 2 ^ (n ^ clockExp p) := by
  have hL := le_regionLength p n
  set L := regionLength p n with hLdef
  -- the sum is at most a constant times `L ^ 2`
  have h1 : 2 * n + 5 + (layoutBound p n + coreBound p L) ≤
      (8 * p.deg + 16 * p.digit + 17) * L ^ 2 := by
    unfold layoutBound coreBound
    rw [← hLdef]
    have h4 : 4 ≤ L := by omega
    have hLL : 4 * L ≤ L ^ 2 := by nlinarith
    have e : (4 * (p.digit * L) + 5) * (2 * L + 5) =
        8 * p.digit * L ^ 2 + 20 * p.digit * L + 10 * L + 25 := by ring
    have hd : 20 * p.digit * L ≤ 5 * p.digit * L ^ 2 := by nlinarith [Nat.zero_le p.digit]
    nlinarith
  -- the square of the region length is a power of two
  have h2 : L ^ 2 ≤ 2 ^ (2 * n + 2 * p.reps * n ^ (2 * p.deg)) := by
    have hn2 : n + 2 ≤ 2 ^ n := add_two_le_two_pow n hn
    have hnn : n + 2 ≤ n ^ 2 := by nlinarith
    have hpw : (n + 2) ^ p.deg ≤ n ^ (2 * p.deg) := by
      rw [pow_mul]
      exact Nat.pow_le_pow_left hnn _
    calc L ^ 2 = (n + 2) ^ 2 * 2 ^ (2 * (p.reps * (n + 2) ^ p.deg)) := by
          rw [hLdef, regionLength, mul_pow, ← pow_mul, Nat.mul_comm _ 2]
      _ ≤ (2 ^ n) ^ 2 * 2 ^ (2 * (p.reps * n ^ (2 * p.deg))) :=
          Nat.mul_le_mul (Nat.pow_le_pow_left hn2 2) (Nat.pow_le_pow_right (by norm_num)
            (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hpw)))
      _ = 2 ^ (2 * n + 2 * p.reps * n ^ (2 * p.deg)) := by
          rw [← pow_mul, ← pow_add, Nat.mul_comm n 2, Nat.mul_assoc]
  -- the exponents add up to at most `n ^ clockExp p`
  have h3 : 8 * p.deg + 16 * p.digit + 17 + (2 * n + 2 * p.reps * n ^ (2 * p.deg)) ≤
      n ^ clockExp p := by
    have ha : 8 * p.deg + 16 * p.digit + 17 ≤ n ^ (clockExp p - 2) :=
      (le_pow_self_of_two_le n _ hn).trans
        (Nat.pow_le_pow_right (by omega) (by unfold clockExp; omega))
    have hb : 2 * n ≤ n ^ (clockExp p - 2) :=
      calc 2 * n ≤ n ^ 2 := by nlinarith
        _ ≤ n ^ (clockExp p - 2) := Nat.pow_le_pow_right (by omega) (by unfold clockExp; omega)
    have hc : 2 * p.reps * n ^ (2 * p.deg) ≤ n ^ (clockExp p - 2) :=
      calc 2 * p.reps * n ^ (2 * p.deg) ≤ n ^ (2 * p.reps) * n ^ (2 * p.deg) :=
            Nat.mul_le_mul_right _ (le_pow_self_of_two_le n _ hn)
        _ = n ^ (2 * p.reps + 2 * p.deg) := (pow_add _ _ _).symm
        _ ≤ n ^ (clockExp p - 2) := Nat.pow_le_pow_right (by omega) (by unfold clockExp; omega)
    have hk : n ^ clockExp p = n ^ (clockExp p - 2) * n ^ 2 := by
      have e : clockExp p - 2 + 2 = clockExp p := by
        unfold clockExp
        omega
      rw [← pow_add, e]
    have h4 : 4 ≤ n ^ 2 := by nlinarith
    rw [hk]
    nlinarith
  calc 2 * n + 5 + (layoutBound p n + coreBound p L) ≤
        (8 * p.deg + 16 * p.digit + 17) * L ^ 2 := h1
    _ ≤ 2 ^ (8 * p.deg + 16 * p.digit + 17) *
        2 ^ (2 * n + 2 * p.reps * n ^ (2 * p.deg)) :=
        Nat.mul_le_mul Nat.lt_two_pow_self.le h2
    _ = 2 ^ (8 * p.deg + 16 * p.digit + 17 + (2 * n + 2 * p.reps * n ^ (2 * p.deg))) :=
        (pow_add _ _ _).symm
    _ ≤ 2 ^ (n ^ clockExp p) := Nat.pow_le_pow_right (by norm_num) h3

/-- The region is long enough for the space bound `2 ^ q(n)` of a polynomial `q`, if the layout
routine is repeated `q(1)` times with nesting depth the degree of `q`. -/
theorem two_pow_eval_le (q : Polynomial ℕ) (n : ℕ) :
    2 ^ q.eval n ≤ (n + 2) * 2 ^ (q.eval 1 * (n + 2) ^ q.natDegree) := by
  have h : q.eval n ≤ q.eval 1 * (n + 2) ^ q.natDegree := by
    rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [one_pow, mul_one]
    refine Nat.mul_le_mul_left _ ?_
    calc n ^ i ≤ (n + 2) ^ i := Nat.pow_le_pow_left (by omega) i
      _ ≤ (n + 2) ^ q.natDegree :=
        Nat.pow_le_pow_right (by omega) (by simpa [Nat.lt_succ_iff] using hi)
  calc 2 ^ q.eval n ≤ 2 ^ (q.eval 1 * (n + 2) ^ q.natDegree) :=
        Nat.pow_le_pow_right (by norm_num) h
    _ ≤ (n + 2) * 2 ^ (q.eval 1 * (n + 2) ^ q.natDegree) :=
        Nat.le_mul_of_pos_left _ (by omega)

/-- A counter that starts at `(|Q| + |Γ| + 2) · L` allows for walks as long as the number of
configurations with `L` work cells. -/
theorem card_config_le (N : Machine) (n L : ℕ) (hL : n + 2 ≤ L) :
    Fintype.card (Config N n L) ≤ 2 ^ ((Fintype.card N.Q + Fintype.card N.Γ + 2) * L) := by
  rw [Lax434930Proofs.SavitchProofs.configuration_count]
  generalize Fintype.card N.Q = q
  generalize Fintype.card N.Γ = g
  have hq : q ≤ 2 ^ q := Nat.lt_two_pow_self.le
  have hs : L ≤ 2 ^ L := Nat.lt_two_pow_self.le
  have hg : g ^ L ≤ 2 ^ (g * L) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le L
  calc q * (n + 2) * L * g ^ L ≤ 2 ^ q * 2 ^ L * 2 ^ L * 2 ^ (g * L) :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hq (hL.trans hs)) hs) hg
    _ = 2 ^ (q + L + L + g * L) := by simp only [pow_add]
    _ ≤ 2 ^ ((q + g + 2) * L) := by
        refine Nat.pow_le_pow_right (by norm_num) ?_
        have : q ≤ q * L := Nat.le_mul_of_pos_right _ (by omega)
        nlinarith

end Lax238815Proofs.Alternation.SpaceInTime
