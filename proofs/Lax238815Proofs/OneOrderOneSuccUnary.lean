import Lax238815.OneOrderOneSuccUnary
import Lax238815.OneOrderOneSucc
import Lax238815.TwoVariableHardness
import Lax238815Proofs.NexptimeClosure
import Lax238815Proofs.PolyTimeClosure
import Lax238815Proofs.SymbolFilters

set_option linter.unusedVariables.analyzeTactics true

/-!
# One linear order and the successor of another, with unary auxiliary symbols

Finite satisfiability of `FO²[{⪯₁, S₂}]` over signatures without auxiliary non-unary predicates or
constant symbols is `NExpTime`-complete. The paper states this without proof, in the column of
unary auxiliary symbols of Table 1, with Theorem 3.1 as its source; by the caption of the table,
the lower bound is inherited from `FO²`. The upper bound comes from the one of Theorem 3.1, since
every sentence over such a signature is in particular a sentence with arbitrary auxiliary symbols:
the restricted problem reduces to the unrestricted one. The lower bound is that of `FO²` over such
signatures, since a sentence of `FO²` over such a signature is one of `FO²[{⪯₁, S₂}]` and has a
finite model if and only if it has a finite ordered one.
-/

namespace Lax238815Proofs

open Lax238815.Syntax Lax238815.DecisionProblems Lax238815.PolynomialTime

/-- Paper (Table 1, row `{⪯₁, S₂}`, column of unary auxiliary symbols):
"\ours{$\NExpTime$-complete}{Thm.~\ref{thm:one-order-one-succ}}"

The membership half of Theorem 3.1: finite satisfiability of `FO²[{⪯₁, S₂}]` is in
`NExpTime`.

Paper uses: Lax238815.OneOrderOneSucc.one_order_one_succ -/
theorem OneOrderOneSuccUnary.step1 :
    finSatProblem {OrdSym.le 1, OrdSym.succ 2} ∈ NEXPTIME := by
  exact Lax238815.OneOrderOneSucc.one_order_one_succ.1

/-- Not in the paper: Table 1 takes for granted that the upper bound of Theorem 3.1 holds over
signatures without auxiliary non-unary predicates or constant symbols. The evident argument: such
a sentence is in particular one with arbitrary auxiliary symbols, with the same finite ordered
models, so the restricted problem reduces to the unrestricted one. Instances are words. A word
that codes a sentence with a constant or with an auxiliary predicate of arity other than `1` is a
no-instance of the restricted problem, though the sentence may have a finite ordered model. So the
reduction keeps the codes of the sentences of the restriction and sends every other word to a
no-instance.

Paper uses: none -/
theorem OneOrderOneSuccUnary.step2 :
    Reduces (unaryFinSatProblem {OrdSym.le 1, OrdSym.succ 2})
      (finSatProblem {OrdSym.le 1, OrdSym.succ 2}) := by
  exact Lax238815Proofs.SymbolFilters.reduces_unaryFinSat_finSat _

/-- Paper (caption of Table 1): "Lower bounds carry over from unary to arbitrary signatures, and
every $\NExpTime$ one is inherited from~$\FOt$~\cite[Cor.~5.4]{GraedelKV97}."

Not in the paper: the caption does not say which lower bound of `FO²` is meant; for the column
of unary auxiliary symbols it is the one over signatures without auxiliary non-unary predicates
or constant symbols.

Paper uses: Lax238815.TwoVariableHardness.two_variable_hardness_unary -/
theorem OneOrderOneSuccUnary.step3 : Hard NEXPTIME (unaryFinSatProblem ∅) := by
  exact Lax238815.TwoVariableHardness.two_variable_hardness_unary

/-- Not in the paper: the caption of Table 1 says that the lower bound is inherited from `FO²`,
but not how. The evident argument: a sentence of `FO²` is a sentence of `FO²[{⪯₁, S₂}]` without
distinguished symbols, with the same auxiliary symbols, and it has a finite model if and only if
it has a finite ordered one: interpret `⪯₁` by a linear order and `S₂` by the successor relation
of another. Instances are words. A word that codes a sentence mentioning `⪯₁` or `S₂` is a
no-instance of the problem for `FO²`, though the sentence may have a finite ordered model. So the
reduction keeps the codes of the sentences without distinguished symbols and sends every other
word to a no-instance.

Paper uses: none -/
theorem OneOrderOneSuccUnary.step4 :
    Reduces (unaryFinSatProblem ∅) (unaryFinSatProblem {OrdSym.le 1, OrdSym.succ 2}) := by
  refine Lax238815Proofs.SymbolFilters.reduces_unaryFinSat_of_subset true true
    (Set.empty_subset _) fun o _ => ?_
  cases o <;> simp [Lax238815Proofs.SymbolFilters.forbidden]

/--
---
conclusion: Lax238815.OneOrderOneSuccUnary.one_order_one_succ_unary
assumptions:
  - Lax238815.OneOrderOneSucc.one_order_one_succ
  - Lax238815.TwoVariableHardness.two_variable_hardness_unary
---
The paper states this without proof. The evident argument: membership by Theorem 3.1, as the
restricted problem reduces to the unrestricted one; hardness inherited from `FO²` over
signatures without auxiliary non-unary predicates or constant symbols, as such a sentence of
`FO²` is one of `FO²[{⪯₁, S₂}]`, with the same finite satisfiability.
-/
theorem OneOrderOneSuccUnary :
    Complete NEXPTIME (unaryFinSatProblem {OrdSym.le 1, OrdSym.succ 2}) := by
  -- paper (Table 1, row {⪯₁, S₂}, column of unary auxiliary symbols): "NExpTime-complete ★",
  -- source "Thm. 3.1"
  have hsat : finSatProblem {OrdSym.le 1, OrdSym.succ 2} ∈ NEXPTIME :=
    Lax238815Proofs.OneOrderOneSuccUnary.step1
  -- not in the paper: the restricted problem reduces to the unrestricted one
  have hred : Reduces (unaryFinSatProblem {OrdSym.le 1, OrdSym.succ 2})
      (finSatProblem {OrdSym.le 1, OrdSym.succ 2}) :=
    Lax238815Proofs.OneOrderOneSuccUnary.step2
  -- not in the paper: `NExpTime` is closed under polynomial-time reductions
  have hupper : unaryFinSatProblem {OrdSym.le 1, OrdSym.succ 2} ∈ NEXPTIME :=
    Lax238815Proofs.NexptimeClosure.mem_NEXPTIME_of_reduces hred hsat
  -- paper (caption of Table 1): "Lower bounds carry over from unary to arbitrary signatures, and
  -- every NExpTime one is inherited from FO² [Cor. 5.4]"
  have hhard₀ : Hard NEXPTIME (unaryFinSatProblem ∅) :=
    Lax238815Proofs.OneOrderOneSuccUnary.step3
  -- not in the paper: a sentence of `FO²` is one of `FO²[{⪯₁, S₂}]`, with the same finite
  -- satisfiability, which gives a reduction of the first problem to the second
  have hred' : Reduces (unaryFinSatProblem ∅)
      (unaryFinSatProblem {OrdSym.le 1, OrdSym.succ 2}) :=
    Lax238815Proofs.OneOrderOneSuccUnary.step4
  -- hardness for `NExpTime` transfers along the reduction `hred'`
  have hhard : Hard NEXPTIME (unaryFinSatProblem {OrdSym.le 1, OrdSym.succ 2}) :=
    Lax238815Proofs.PolyTimeClosure.Hard.of_reduces hhard₀ hred'
  exact ⟨hupper, hhard⟩

end Lax238815Proofs
