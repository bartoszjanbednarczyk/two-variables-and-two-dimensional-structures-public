import Lax238815Proofs.SpaceBridge.Loop
import Lax238815Proofs.SpaceBridge.Layout
import Lax238815Proofs.SpaceBridge.Tests
import Lax238815Proofs.SpaceBridge.Verifier
import Lax238815Proofs.Savitch.SpaceMonotone
import Lax238815Proofs.TimeBridge
import Lax434930Proofs.FiniteAlphabet

/-!
# From polynomial-time tests of exponentially long walks to exponential space

A *walk* for an input `w` is a finite nonempty sequence of words, each of length at most
`2 ^ p(|w|)` for a polynomial `p`, whose first word passes a start test, whose consecutive
words pass a step test, and whose last word passes a final test. The three tests are computable
in polynomial time and read the input as well: the start and the final test are applied to
the pair of `w` and a word, and the step test to the pair of `w` and the pair of two
consecutive words. The language of the inputs that have a walk is in `NExpSpace`
(`nexpspace_of_walk`), also when the tests read a polynomial-time translation of the input
(`nexpspace_of_walk_comp`).

This is the space analogue of `Lax238815Proofs.TimeBridge.nexptime_of_verifier`. There is no
bound on the number of words of a walk, which may be doubly exponential in `|w|`; the
nondeterministic machine keeps only the last word, guesses the next one, and counts its rounds
in binary to make all its computations halt. The machine is the walk machine of the modules
of the folder `SpaceBridge`, compiled from a nondeterministic stack program with the compilers
of lax-434930.
-/

namespace Lax238815Proofs.SpaceBridge

open Turing Lax434930.PolynomialTime Lax434930.SpaceBounds
open Lax434930.Certificates Lax238815.DecisionProblems Lax238815.PolynomialTime
open Lax434930Proofs Lax238815Proofs.TimeBridge
open Lax238815Proofs.Savitch.SpaceMonotone

-- adapted from lax-434930 (Apache-2.0)
/-- The path theorem for a machine: if `g` has a layout in `t` instructions and a
polynomial-time machine computes the Boolean function `V`, then the inputs `w` with a path
of the step relation that has at least one step, leaves the empty word and first returns to
it at its end (`Wins`) form a language in nondeterministic space polynomial in
`n + g n + t n`. A step of the relation leads from a word `c` to a word `y` of length at most
`g(|w|)` such that `V` accepts the pair of `w` and `c ++ true :: y`. -/
theorem nspace_of_layout_computer {g t : ℕ → ℕ} (L : Layout g t) {V : Word → Bool}
    (M : TM2ComputableInPolyTime id Computability.encodeBool V) :
    ∃ q : Polynomial ℕ,
      {w : Word | ∃ k, Wins (WalkMachine.Step V (g w.length) w) k []} ∈
        NSPACE (fun n => q.eval (n + g n + t n)) := by
  obtain ⟨N, -, hN⟩ := FiniteAlphabet.computer M
  let : ∀ k, Fintype (N.tm.Γ k) := fun k => @Fintype.ofFinite _ (hN k)
  obtain ⟨q, hq⟩ := WalkMachine.space_le N g t
  exact ⟨q, nspace_mono hq (WalkMachine.nspace N L)⟩

/-- The path theorem for a verifier computable in polynomial time: if `g` has a layout in
`t` instructions, then the inputs `w` with a path of the step relation of `V` that has at
least one step, leaves the empty word and first returns to it at its end (`Wins`) form a
language in nondeterministic space polynomial in `n + g n + t n`. A step of the relation
leads from a word `c` to a word `y` of length at most `g(|w|)` such that `V` accepts the pair
of `w` and `c ++ true :: y`. -/
theorem nspace_of_layout {g t : ℕ → ℕ} (L : Layout g t) (V : Word → Bool)
    (hV : PolyTime fun z => [V z]) :
    ∃ q : Polynomial ℕ,
      {w : Word | ∃ k, Wins (WalkMachine.Step V (g w.length) w) k []} ∈
        NSPACE (fun n => q.eval (n + g n + t n)) := by
  obtain ⟨M⟩ := (polyTime_bool_iff V).mp hV
  exact nspace_of_layout_computer L M

/-- A number plus two powers of two with small summands is at most a power of two. -/
private lemma add_pow_add_le (n a b : ℕ) :
    n + (2 ^ a + 2) + (2 ^ b + 4) ≤ 2 ^ (n + 6 + a + b + 2) := by
  have := add_two_pow_le (n + 6) a b
  omega

/-- Walks through words of exponential length with tests computable in polynomial time give
a language in `NExpSpace`: for a polynomial `p` and tests `I`, `S` and `F` computable in
polynomial time, the words `w` for which there is a nonempty list of words of length at most
`2 ^ p(|w|)` whose first word `c` satisfies `I (pair w c)`, whose consecutive words `c`, `d`
satisfy `S (pair w (pair c d))`, and whose last word `c` satisfies `F (pair w c)`, form a
language in `NExpSpace`. -/
theorem nexpspace_of_walk (p : Polynomial ℕ) (I S F : Word → Bool)
    (hI : PolyTime fun z => [I z]) (hS : PolyTime fun z => [S z])
    (hF : PolyTime fun z => [F z]) :
    {w : Word | ∃ cs : List Word, ∃ h : cs ≠ [],
        (∀ c ∈ cs, c.length ≤ 2 ^ p.eval w.length) ∧
        I (pair w (cs.head h)) = true ∧
        cs.IsChain (fun c d => S (pair w (pair c d)) = true) ∧
        F (pair w (cs.getLast h)) = true} ∈ NEXPSPACE := by
  obtain ⟨q, hq⟩ := nspace_of_layout (expLayoutAddTwo (p + 1)) (verifier I S F)
    (polyTime_verifier hI hS hF)
  have hset : {w : Word | ∃ k, Wins (WalkMachine.Step (verifier I S F)
      (2 ^ (p + 1).eval w.length + 2) w) k []} =
      {w : Word | ∃ cs : List Word, ∃ h : cs ≠ [],
        (∀ c ∈ cs, c.length ≤ 2 ^ p.eval w.length) ∧
        I (pair w (cs.head h)) = true ∧
        cs.IsChain (fun c d => S (pair w (pair c d)) = true) ∧
        F (pair w (cs.getLast h)) = true} := by
    ext w
    have hG : 2 ^ (p + 1).eval w.length + 2 = 2 * 2 ^ p.eval w.length + 2 := by
      rw [Polynomial.eval_add, Polynomial.eval_one, pow_succ]
      omega
    change (∃ k, Wins (WalkMachine.Step (verifier I S F)
      (2 ^ (p + 1).eval w.length + 2) w) k []) ↔ _
    rw [hG]
    exact wins_iff_walk I S F _ w
  rw [hset] at hq
  refine ⟨Polynomial.C (q.eval 1) +
    (Polynomial.X + Polynomial.C 6 + (p + 1) + ExpLayout.exponent (p + 1) + Polynomial.C 2) *
      Polynomial.C q.natDegree, nspace_mono (fun n => ?_) hq⟩
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_one]
  refine (PolynomialComposition.eval_mono q ?_).trans (eval_two_pow_le q _)
  have h := add_pow_add_le n (p.eval n + 1) ((ExpLayout.exponent (p + 1)).eval n)
  simpa only [Polynomial.eval_add, Polynomial.eval_one] using h

open Lax238815Proofs.PolyTimeClosure in
/-- Walks whose tests read a translation of the input: if `ρ` is computable in polynomial
time, then the statement of `nexpspace_of_walk` holds with the tests applied to `ρ w` in
place of the input `w`. The words of the walk have length at most `2 ^ p(|w|)`, where `w` is
the input itself and not its translation. -/
theorem nexpspace_of_walk_comp (p : Polynomial ℕ) (ρ : Word → Word) (hρ : PolyTime ρ)
    (I S F : Word → Bool) (hI : PolyTime fun z => [I z]) (hS : PolyTime fun z => [S z])
    (hF : PolyTime fun z => [F z]) :
    {w : Word | ∃ cs : List Word, ∃ h : cs ≠ [],
        (∀ c ∈ cs, c.length ≤ 2 ^ p.eval w.length) ∧
        I (pair (ρ w) (cs.head h)) = true ∧
        cs.IsChain (fun c d => S (pair (ρ w) (pair c d)) = true) ∧
        F (pair (ρ w) (cs.getLast h)) = true} ∈ NEXPSPACE := by
  have hr : PolyTime fun z => pair (ρ (pairFst z)) (pairSnd z) :=
    polyTime_pair (PolyTimeBasics.polyTime_comp polyTime_pairFst hρ) polyTime_pairSnd
  have h := nexpspace_of_walk p (fun z => I (pair (ρ (pairFst z)) (pairSnd z)))
    (fun z => S (pair (ρ (pairFst z)) (pairSnd z)))
    (fun z => F (pair (ρ (pairFst z)) (pairSnd z)))
    (polyTime_test_comp hI hr) (polyTime_test_comp hS hr) (polyTime_test_comp hF hr)
  simpa only [pairFst_pair, pairSnd_pair] using h

end Lax238815Proofs.SpaceBridge
