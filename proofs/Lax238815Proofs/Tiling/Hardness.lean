import Lax238815Proofs.InvarianceReduction
import Lax238815Proofs.TilingToTwoVariable
import Lax238815Proofs.TimeToTiling

/-!
# Hardness from tilings

Every language in `NExpTime` reduces to a bounded tiling problem with grids of side
`2 ^ q(n)` (`Lax238815Proofs.TimeToTiling`). Hence finite satisfiability of two-variable
logic is hard for `NExpTime`, already over signatures without auxiliary non-unary predicates
or constant symbols, and both finite validity over structures with at least two elements and
order-invariance are hard for `coNExpTime`.

All three reductions send an instance `c` of the tiling problem to a sentence built from the
tiling sentence `φ` of `c`:

* to `φ` itself, which has a finite model exactly if `c` has a tiling
  (`Lax238815Proofs.TilingToTwoVariable`), and which has no constants and only unary
  predicates (`tilingSentence_unaryAuxiliary`), so that the reduction also serves the problem
  over such signatures (`Lax238815Proofs.TilingToTwoVariable.tiling_to_two_variable_unary`);
* to `¬φ`, which holds in every finite structure with at least two elements exactly if `c`
  has no tiling, because the model built from a tiling has at least two elements
  (`mem_validityProblem_iff`);
* to `(¬¬φ) → ψ_<`, where `ψ_<` says that the largest element satisfies the predicate `0`,
  which does not occur in `φ`. By `Lax238815Proofs.InvarianceReduction` applied to `¬φ`,
  this sentence is order-invariant exactly if `¬φ` holds in every finite structure with at
  least two elements (`mem_invarianceProblem_iff`).

For the two problems in `coNExpTime`, the tiling problem is the one of the complement of the
given language.
-/

namespace Lax238815Proofs.Tiling

open Lax238815.Syntax Lax238815.BoundedTiling Lax238815.DecisionProblems
open Lax238815.PolynomialTime Lax238815.SentenceCodes
open Lax238815.ValidityHardness Lax238815.InvarianceReduction
open Lax434930.PolynomialTime
open Lax238815Proofs.PolyTimeBasics Lax238815Proofs.CodeFacts

/-- Finite satisfiability of `FO²` is hard for `NExpTime`. -/
theorem hard_finSat : Hard NEXPTIME (finSatProblem ∅) := by
  intro A hA
  obtain ⟨k, T, q, hq, hred⟩ := TimeToTiling A hA
  exact reduces_trans hred (TilingToTwoVariable T q hq)

/-- Finite satisfiability of `FO²` over signatures without auxiliary non-unary predicates or
constant symbols is hard for `NExpTime`. -/
theorem hard_unaryFinSat : Hard NEXPTIME (unaryFinSatProblem ∅) := by
  intro A hA
  obtain ⟨k, T, q, hq, hred⟩ := TimeToTiling A hA
  exact reduces_trans hred (TilingToTwoVariable.tiling_to_two_variable_unary T q hq)

/-- For a polynomial `q` with `n ≤ q(n)` and the tiling sentence `φ` of `c` for grids of
side `2 ^ q(|c|)`, the code of `(¬¬φ) → ψ_<` is an order-invariant sentence of `FO²` exactly
if `c` is not in the tiling problem. -/
theorem mem_invarianceProblem_iff {k : ℕ} (T : TilingSystem (Fin k)) (q : Polynomial ℕ)
    (hq : ∀ n, n ≤ q.eval n) (c : List (Fin k)) :
    code (Formula.imp (.neg (.neg (tilingSentence T (q.eval c.length) c))) (psiMax 0)) ∈
        invarianceProblem {OrdSym.le 1} ↔
      c ∉ BTP T (fun n => 2 ^ q.eval n) := by
  rw [invarianceProblem, mem_problem_code, ← validAtLeastTwo_neg_iff T q hq c,
    ← InvarianceReduction _ (neg_tilingSentence_mem_FO2 T _ c) 0
      (zero_notMem_preds_neg T _ c)]
  exact and_iff_right (invSentence_mem_FO2 T _ c)

/-- Finite validity of `FO²` over structures with at least two elements is hard for
`coNExpTime`. -/
theorem hard_validity : Hard coNEXPTIME validityProblem := by
  intro A hA
  obtain ⟨k, T, q, hq, f, hf, hfA⟩ := TimeToTiling Aᶜ hA
  refine ⟨_, polyTime_comp hf (polyTime_code_neg_tilingSentence T q), fun w => ?_⟩
  rw [Function.comp_apply, mem_validityProblem_iff T q hq (f w), ← hfA w, Set.mem_compl_iff,
    not_not]

/-- Order-invariance of `FO²`-sentences is hard for `coNExpTime`. -/
theorem hard_invariance : Hard coNEXPTIME (invarianceProblem {OrdSym.le 1}) := by
  intro A hA
  obtain ⟨k, T, q, hq, f, hf, hfA⟩ := TimeToTiling Aᶜ hA
  refine ⟨_, polyTime_comp hf (polyTime_code_invSentence T q), fun w => ?_⟩
  rw [Function.comp_apply, mem_invarianceProblem_iff T q hq (f w), ← hfA w,
    Set.mem_compl_iff, not_not]

end Lax238815Proofs.Tiling
