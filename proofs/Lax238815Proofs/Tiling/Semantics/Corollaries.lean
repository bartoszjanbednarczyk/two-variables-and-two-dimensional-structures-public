import Lax238815Proofs.Tiling.Semantics.Model
import Lax238815Proofs.Tiling.Semantics.Tiling
import Lax238815Proofs.CodeFacts.Readability
import Lax238815.DecisionProblems
import Lax238815.ValidityHardness

/-!
# Bounded tiling, finite satisfiability and finite validity

For a word `c` shorter than `2 ^ m`, the sentence of the instance `c` for the grid of side
`2 ^ m` has a finite model if and only if this grid has a tiling with initial condition `c`
(`finSat_tilingSentence_iff`).

Let `q` be a polynomial with `n ≤ q(n)` for all `n`, and take `m = q(|c|)`, so that every
word `c` is shorter than `2 ^ m`. Then the sentence has a finite model if and only if `c` is
a positive instance of the bounded tiling problem with grids of side `2 ^ q(n)`
(`finSat_iff`). Hence its code is a yes-instance of the finite satisfiability problem of
`FO²` exactly for the positive instances (`mem_finSatProblem_iff`); as the sentence has no
constants and only unary predicates, the same holds for the problem over signatures without
auxiliary non-unary predicates or constant symbols (`mem_unaryFinSatProblem_iff`). Its
negation holds in all finite structures with at least two elements exactly for the negative
instances (`validAtLeastTwo_neg_iff`), and so the code of the negation is a yes-instance of
the finite validity problem over these structures exactly for the negative ones
(`mem_validityProblem_iff`).
-/

namespace Lax238815Proofs.Tiling

open Lax238815.Syntax Lax238815.Semantics Lax238815.BoundedTiling
open Lax238815.OrderedStructures Lax238815.FiniteValidity Lax238815.SentenceCodes
open Lax238815.DecisionProblems Lax238815.ValidityHardness
open Lax238815Proofs.CodeFacts

variable {k : ℕ} (T : TilingSystem (Fin k))

/-- Every structure is ordered with respect to the empty set of distinguished symbols:
nothing is required of it. -/
theorem ordered_empty {A : Type} (𝔄 : Struct ℕ ℕ A) : Ordered ∅ 𝔄 :=
  ⟨fun _ h => absurd h (Set.notMem_empty _), fun _ h => absurd h (Set.notMem_empty _)⟩

/-- For a word `c` shorter than `2 ^ m`, the sentence of the instance has a finite model if
and only if the grid of side `2 ^ m` has a tiling with initial condition `c`. -/
theorem finSat_tilingSentence_iff {m : ℕ} {c : List (Fin k)} (hc : c.length < 2 ^ m) :
    FinSat ∅ (tilingSentence T m c) ↔
      ∃ t : ℕ → ℕ → Fin k, T.Tiles (2 ^ m) t ∧ Initial t c := by
  constructor
  · rintro ⟨A, _, ⟨a⟩, 𝔄, -, h⟩
    exact tiling_of_model (h fun _ => a)
  · intro ht
    obtain ⟨A, hA, 𝔄, ⟨a, -, -⟩, h⟩ := exists_model_of_tiling hc ht
    exact ⟨A, hA, ⟨a⟩, 𝔄, ordered_empty 𝔄, h⟩

variable (q : Polynomial ℕ) (hq : ∀ n, n ≤ q.eval n) (c : List (Fin k))
include hq

/-- If `n ≤ q(n)` for all `n`, then a word `c` is shorter than the side `2 ^ q(|c|)` of its
grid. -/
theorem length_lt_side : c.length < 2 ^ q.eval c.length :=
  lt_of_le_of_lt (hq _) Nat.lt_two_pow_self

/-- Let `n ≤ q(n)` for all `n`. The sentence of the instance `c`, for the grid of side
`2 ^ q(|c|)`, has a finite model if and only if `c` is a positive instance of the bounded
tiling problem with grids of side `2 ^ q(n)`. -/
theorem finSat_iff :
    FinSat ∅ (tilingSentence T (q.eval c.length) c) ↔ c ∈ BTP T (fun n => 2 ^ q.eval n) := by
  rw [finSat_tilingSentence_iff T (length_lt_side q hq c)]
  exact (and_iff_right (length_lt_side q hq c)).symm

/-- Let `n ≤ q(n)` for all `n`. The code of the sentence of the instance `c`, for the grid of
side `2 ^ q(|c|)`, is a yes-instance of finite satisfiability of `FO²` if and only if `c` is
a positive instance of the bounded tiling problem with grids of side `2 ^ q(n)`. -/
theorem mem_finSatProblem_iff :
    code (tilingSentence T (q.eval c.length) c) ∈ finSatProblem ∅ ↔
      c ∈ BTP T (fun n => 2 ^ q.eval n) := by
  rw [finSatProblem, mem_problem_code, ← finSat_iff T q hq c]
  exact and_iff_right (tilingSentence_mem_FO2 T _ c)

/-- Let `n ≤ q(n)` for all `n`. The code of the sentence of the instance `c`, for the grid of
side `2 ^ q(|c|)`, is a yes-instance of finite satisfiability of `FO²` over signatures without
auxiliary non-unary predicates or constant symbols if and only if `c` is a positive instance
of the bounded tiling problem with grids of side `2 ^ q(n)`. -/
theorem mem_unaryFinSatProblem_iff :
    code (tilingSentence T (q.eval c.length) c) ∈ unaryFinSatProblem ∅ ↔
      c ∈ BTP T (fun n => 2 ^ q.eval n) := by
  rw [unaryFinSatProblem, mem_problem_code, ← finSat_iff T q hq c]
  exact (and_iff_right (tilingSentence_mem_FO2 T _ c)).trans
    (and_iff_right (tilingSentence_unaryAuxiliary T _ c))

/-- Let `n ≤ q(n)` for all `n`. The negation of the sentence of the instance `c`, for the
grid of side `2 ^ q(|c|)`, holds in all finite structures with at least two elements if and
only if `c` is a negative instance of the bounded tiling problem with grids of side
`2 ^ q(n)`. -/
theorem validAtLeastTwo_neg_iff :
    ValidAtLeastTwo (Formula.neg (tilingSentence T (q.eval c.length) c)) ↔
      c ∉ BTP T (fun n => 2 ^ q.eval n) := by
  have hc := length_lt_side q hq c
  constructor
  · rintro h ⟨-, ht⟩
    obtain ⟨A, hA, 𝔄, hab, hmod⟩ := exists_model_of_tiling hc ht
    exact h A 𝔄 hab (fun _ => hab.choose) (hmod _)
  · intro h A _ 𝔄 _ g hsat
    exact h ⟨hc, tiling_of_model hsat⟩

/-- Let `n ≤ q(n)` for all `n`. The code of the negation of the sentence of the instance `c`,
for the grid of side `2 ^ q(|c|)`, is a yes-instance of finite validity of `FO²` over
structures with at least two elements if and only if `c` is a negative instance of the
bounded tiling problem with grids of side `2 ^ q(n)`. -/
theorem mem_validityProblem_iff :
    code (Formula.neg (tilingSentence T (q.eval c.length) c)) ∈ validityProblem ↔
      c ∉ BTP T (fun n => 2 ^ q.eval n) := by
  rw [validityProblem, mem_problem_code, ← validAtLeastTwo_neg_iff T q hq c]
  exact and_iff_right (neg_tilingSentence_mem_FO2 T _ c)

end Lax238815Proofs.Tiling
