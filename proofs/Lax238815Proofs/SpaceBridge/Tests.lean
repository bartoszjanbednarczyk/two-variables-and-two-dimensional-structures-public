import Lax238815Proofs.PolyTimeClosure

/-!
# Boolean tests computable in polynomial time

A *test* is a Boolean function `T` of words such that the function `z ↦ [T z]`, whose value
is a word of one letter, is computable in polynomial time. The tests of a walk in
`Lax238815Proofs.SpaceBridge` have this form. This file shows that tests are closed under
composition with a function computable in polynomial time (`polyTime_test_comp`), under
conjunction (`polyTime_test_and`), under disjunction (`polyTime_test_or`) and under negation
(`polyTime_test_not`).
-/

namespace Lax238815Proofs.SpaceBridge

open Lax434930.PolynomialTime Lax238815.PolynomialTime
open Lax238815Proofs.PolyTimeBasics Lax238815Proofs.PolyTimeClosure

/-- A test composed with a function computable in polynomial time is a test: if the test `T`
is computable in polynomial time and so is `ρ`, then the test `T ∘ ρ` is computable in
polynomial time. This is `Lax238815Proofs.PolyTimeBasics.polyTime_comp` for tests. Hence the
hypotheses of `nexpspace_of_walk` are stable under polynomial-time translations of the words
that the tests read. -/
theorem polyTime_test_comp {T : Word → Bool} (hT : PolyTime fun z => [T z]) {ρ : Word → Word}
    (hρ : PolyTime ρ) : PolyTime fun z => [T (ρ z)] :=
  polyTime_comp hρ hT

/-- The conjunction of two tests is a test: if the Boolean functions `a` and `b` of words
are computable in polynomial time, then so is `z ↦ a z && b z`. -/
theorem polyTime_test_and {Γ : Type} {a b : List Γ → Bool} (ha : PolyTime fun z => [a z])
    (hb : PolyTime fun z => [b z]) : PolyTime fun z => [a z && b z] := by
  have := finite_of_polyTime ha
  have := Fintype.ofFinite Γ
  exact polyTime_of_eq (polyTime_cond ha hb (polyTime_const [false])) fun z => by
    cases a z <;> simp

/-- The disjunction of two tests is a test: if the Boolean functions `a` and `b` of words
are computable in polynomial time, then so is `z ↦ a z || b z`. -/
theorem polyTime_test_or {Γ : Type} {a b : List Γ → Bool} (ha : PolyTime fun z => [a z])
    (hb : PolyTime fun z => [b z]) : PolyTime fun z => [a z || b z] := by
  have := finite_of_polyTime ha
  have := Fintype.ofFinite Γ
  exact polyTime_of_eq (polyTime_cond ha (polyTime_const [true]) hb) fun z => by
    cases a z <;> simp

/-- The negation of a test is a test: if the Boolean function `a` of words is computable in
polynomial time, then so is `z ↦ !a z`. -/
theorem polyTime_test_not {Γ : Type} {a : List Γ → Bool} (ha : PolyTime fun z => [a z]) :
    PolyTime fun z => [!a z] := by
  have := finite_of_polyTime ha
  have := Fintype.ofFinite Γ
  exact polyTime_of_eq (polyTime_cond ha (polyTime_const [false]) (polyTime_const [true]))
    fun z => by cases a z <;> simp

end Lax238815Proofs.SpaceBridge
