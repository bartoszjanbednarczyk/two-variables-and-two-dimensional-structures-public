import Lax238815.ExpspaceCompleteness
import Lax238815.ExpspaceHardness
import Lax238815.ExpspaceMembership
import Lax238815Proofs.PolyTimeClosure
import Lax238815Proofs.ExpspaceClosure
import Lax238815Proofs.SymbolFilters

set_option linter.unusedVariables.analyzeTactics true

/-!
# Two linear orders, with or without the successor of one, are complete for exponential space

Finite satisfiability of `FO²[{⪯₁, ⪯₂}]` and of `FO²[{⪯₁, S₁, ⪯₂}]` is `ExpSpace`-complete, with
arbitrary auxiliary symbols and over signatures without auxiliary non-unary predicates or constant
symbols. The paper states this without proof, as following together from the theorem that two
linear orders are hard for exponential space (Theorem 5.1) and the theorem that two linear orders
and one successor are in exponential space (Theorem 6.1). Every sentence of `FO²[{⪯₁, ⪯₂}]` is a
sentence of `FO²[{⪯₁, S₁, ⪯₂}]`, and it has a finite ordered model with respect to the first set
if and only if it has one with respect to the second: interpret `S₁` by the successor relation of
`⪯₁`. So the problem for the first set reduces to the problem for the second, and the upper bound
of Theorem 6.1 and the lower bound of Theorem 5.1 carry over in the two directions. Every sentence
without auxiliary non-unary predicates or constant symbols is in particular a sentence with
arbitrary auxiliary symbols, so the restricted problems reduce to the unrestricted ones, which
gives their upper bounds; their lower bounds are those of Theorem 5.1 for such signatures.
-/

namespace Lax238815Proofs

open Lax238815.Syntax Lax238815.DecisionProblems Lax238815.PolynomialTime

/-- Paper: "Together, Items~2 and~3 make $\FOt[\set{\lesseq_1, \lesseq_2}]$ and
$\FOt[\set{\lesseq_1, \pS_1, \lesseq_2}]$ $\ExpSpace$-complete"

Item 3 of the list of results is Theorem 6.1: finite satisfiability of `FO²[{⪯₁, S₁, ⪯₂}]` is
in `ExpSpace`.

Paper uses: Lax238815.ExpspaceMembership.expspace_membership -/
theorem ExpspaceCompleteness.step1 :
    finSatProblem {OrdSym.le 1, OrdSym.succ 1, OrdSym.le 2} ∈ EXPSPACE := by
  exact Lax238815.ExpspaceMembership.expspace_membership

/-- Paper: "Together, Items~2 and~3 make $\FOt[\set{\lesseq_1, \lesseq_2}]$ and
$\FOt[\set{\lesseq_1, \pS_1, \lesseq_2}]$ $\ExpSpace$-complete, with and without auxiliary
binary symbols"

Item 2 of the list of results is Theorem 5.1: finite satisfiability of `FO²[{⪯₁, ⪯₂}]` is
`ExpSpace`-hard.

Paper uses: Lax238815.ExpspaceHardness.expspace_hardness -/
theorem ExpspaceCompleteness.step2 : Hard EXPSPACE (finSatProblem {OrdSym.le 1, OrdSym.le 2}) := by
  exact Lax238815.ExpspaceHardness.expspace_hardness

/-- Paper: "Together, Items~2 and~3 make $\FOt[\set{\lesseq_1, \lesseq_2}]$ and
$\FOt[\set{\lesseq_1, \pS_1, \lesseq_2}]$ $\ExpSpace$-complete, with and without auxiliary
binary symbols"

Item 2 of the list of results, Theorem 5.1, over signatures without auxiliary non-unary
predicates or constant symbols.

Paper uses: Lax238815.ExpspaceHardness.expspace_hardness_unary -/
theorem ExpspaceCompleteness.step3 :
    Hard EXPSPACE (unaryFinSatProblem {OrdSym.le 1, OrdSym.le 2}) := by
  exact Lax238815.ExpspaceHardness.expspace_hardness_unary

/-- Not in the paper: the sentence "Together, Items 2 and 3 make …" takes for granted that the
bounds carry over between `{⪯₁, ⪯₂}` and `{⪯₁, S₁, ⪯₂}`. The evident argument: every sentence of
`FO²[{⪯₁, ⪯₂}]` is a sentence of `FO²[{⪯₁, S₁, ⪯₂}]`, and it has a finite ordered model with
respect to `{⪯₁, ⪯₂}` if and only if it has one with respect to `{⪯₁, S₁, ⪯₂}`: interpret `S₁` by
the successor relation of `⪯₁`. Instances are words. A word that codes a sentence mentioning `S₁`
is a no-instance of the problem for `{⪯₁, ⪯₂}`, though the sentence may have a finite ordered
model. So the reduction keeps the codes of the sentences without a successor symbol and sends
every other word to a no-instance.

Paper uses: none -/
theorem ExpspaceCompleteness.step4 :
    Reduces (finSatProblem {OrdSym.le 1, OrdSym.le 2})
      (finSatProblem {OrdSym.le 1, OrdSym.succ 1, OrdSym.le 2}) := by
  exact Lax238815Proofs.SymbolFilters.reduces_finSat_of_subset false true
    (fun o ho => by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ho ⊢
      rcases ho with rfl | rfl <;> simp)
    fun o ho => by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ho ⊢
      rcases ho with rfl | rfl | rfl <;> simp [Lax238815Proofs.SymbolFilters.forbidden]

/-- Not in the paper, as for arbitrary auxiliary symbols. The evident argument: a sentence of
`FO²[{⪯₁, ⪯₂}]` over a signature without auxiliary non-unary predicates or constant symbols is
such a sentence of `FO²[{⪯₁, S₁, ⪯₂}]`, with the same finite satisfiability. As for arbitrary
auxiliary symbols, the reduction keeps the codes of the sentences without a successor symbol and
sends every other word to a no-instance.

Paper uses: none -/
theorem ExpspaceCompleteness.step5 :
    Reduces (unaryFinSatProblem {OrdSym.le 1, OrdSym.le 2})
      (unaryFinSatProblem {OrdSym.le 1, OrdSym.succ 1, OrdSym.le 2}) := by
  exact Lax238815Proofs.SymbolFilters.reduces_unaryFinSat_of_subset false true
    (fun o ho => by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ho ⊢
      rcases ho with rfl | rfl <;> simp)
    fun o ho => by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ho ⊢
      rcases ho with rfl | rfl | rfl <;> simp [Lax238815Proofs.SymbolFilters.forbidden]

/-- Not in the paper: Table 1 and the introduction take for granted that the upper bound
of Theorem 6.1 holds over signatures without auxiliary non-unary predicates or constant symbols.
The evident argument: such a sentence is in particular one with arbitrary auxiliary symbols, with
the same finite ordered models, so the restricted problem reduces to the unrestricted one.
Instances are words. A word that codes a sentence with a constant or with an auxiliary predicate
of arity other than `1` is a no-instance of the restricted problem, though the sentence may have a
finite ordered model. So the reduction keeps the codes of the sentences of the restriction and
sends every other word to a no-instance.

Paper uses: none -/
theorem ExpspaceCompleteness.step6 (O : Set OrdSym) :
    Reduces (unaryFinSatProblem O) (finSatProblem O) := by
  exact Lax238815Proofs.SymbolFilters.reduces_unaryFinSat_finSat O

/--
---
conclusion: Lax238815.ExpspaceCompleteness.two_orders_complete
assumptions:
  - Lax238815.ExpspaceMembership.expspace_membership
  - Lax238815.ExpspaceHardness.expspace_hardness
---
The paper states this without proof. The evident argument: the upper bound of Theorem 6.1
carries over, as the problem for `{⪯₁, ⪯₂}` reduces to the problem for `{⪯₁, S₁, ⪯₂}`; the
lower bound is Theorem 5.1.
-/
theorem ExpspaceCompleteness :
    Complete EXPSPACE (finSatProblem {OrdSym.le 1, OrdSym.le 2}) := by
  -- paper: "Together, Items 2 and 3 make FO²[{⪯₁, ⪯₂}] and FO²[{⪯₁, S₁, ⪯₂}]
  -- ExpSpace-complete"
  have hsat : finSatProblem {OrdSym.le 1, OrdSym.succ 1, OrdSym.le 2} ∈ EXPSPACE :=
    Lax238815Proofs.ExpspaceCompleteness.step1
  -- not in the paper: a sentence of `FO²[{⪯₁, ⪯₂}]` is one of `FO²[{⪯₁, S₁, ⪯₂}]`, with the
  -- same finite satisfiability, which gives a reduction of the first problem to the second
  have hred : Reduces (finSatProblem {OrdSym.le 1, OrdSym.le 2})
      (finSatProblem {OrdSym.le 1, OrdSym.succ 1, OrdSym.le 2}) :=
    Lax238815Proofs.ExpspaceCompleteness.step4
  -- not in the paper: `ExpSpace` is closed under polynomial-time reductions
  have hupper : finSatProblem {OrdSym.le 1, OrdSym.le 2} ∈ EXPSPACE :=
    Lax238815Proofs.ExpspaceClosure.mem_EXPSPACE_of_reduces hred hsat
  -- paper: "Together, Items 2 and 3 make FO²[{⪯₁, ⪯₂}] and FO²[{⪯₁, S₁, ⪯₂}]
  -- ExpSpace-complete, with and without auxiliary binary symbols"
  have hhard : Hard EXPSPACE (finSatProblem {OrdSym.le 1, OrdSym.le 2}) :=
    Lax238815Proofs.ExpspaceCompleteness.step2
  exact ⟨hupper, hhard⟩

/--
---
conclusion: Lax238815.ExpspaceCompleteness.two_orders_complete_unary
assumptions:
  - Lax238815.ExpspaceMembership.expspace_membership
  - Lax238815.ExpspaceHardness.expspace_hardness_unary
---
The paper states this without proof. The evident argument: the upper bound of Theorem 6.1
carries over, as the restricted problem for `{⪯₁, ⪯₂}` reduces to the unrestricted one, and
this to the problem for `{⪯₁, S₁, ⪯₂}`; the lower bound is Theorem 5.1 over signatures without
auxiliary non-unary predicates or constant symbols.
-/
theorem ExpspaceCompleteness.two_orders_complete_unary :
    Complete EXPSPACE (unaryFinSatProblem {OrdSym.le 1, OrdSym.le 2}) := by
  -- paper: "Together, Items 2 and 3 make FO²[{⪯₁, ⪯₂}] and FO²[{⪯₁, S₁, ⪯₂}]
  -- ExpSpace-complete"
  have hsat : finSatProblem {OrdSym.le 1, OrdSym.succ 1, OrdSym.le 2} ∈ EXPSPACE :=
    Lax238815Proofs.ExpspaceCompleteness.step1
  -- not in the paper: the restricted problem reduces to the unrestricted one
  have hred₀ : Reduces (unaryFinSatProblem {OrdSym.le 1, OrdSym.le 2})
      (finSatProblem {OrdSym.le 1, OrdSym.le 2}) :=
    Lax238815Proofs.ExpspaceCompleteness.step6 {OrdSym.le 1, OrdSym.le 2}
  -- not in the paper: the problem for `{⪯₁, ⪯₂}` reduces to the problem for `{⪯₁, S₁, ⪯₂}`
  have hred₁ : Reduces (finSatProblem {OrdSym.le 1, OrdSym.le 2})
      (finSatProblem {OrdSym.le 1, OrdSym.succ 1, OrdSym.le 2}) :=
    Lax238815Proofs.ExpspaceCompleteness.step4
  -- not in the paper: composing the two reductions, and `ExpSpace` is closed under
  -- polynomial-time reductions
  have hupper : unaryFinSatProblem {OrdSym.le 1, OrdSym.le 2} ∈ EXPSPACE :=
    Lax238815Proofs.ExpspaceClosure.mem_EXPSPACE_of_reduces
      (Lax238815Proofs.PolyTimeClosure.Reduces.trans hred₀ hred₁) hsat
  -- paper: "Together, Items 2 and 3 make FO²[{⪯₁, ⪯₂}] and FO²[{⪯₁, S₁, ⪯₂}]
  -- ExpSpace-complete, with and without auxiliary binary symbols"
  have hhard : Hard EXPSPACE (unaryFinSatProblem {OrdSym.le 1, OrdSym.le 2}) :=
    Lax238815Proofs.ExpspaceCompleteness.step3
  exact ⟨hupper, hhard⟩

/--
---
conclusion: Lax238815.ExpspaceCompleteness.two_orders_one_succ_complete
assumptions:
  - Lax238815.ExpspaceMembership.expspace_membership
  - Lax238815.ExpspaceHardness.expspace_hardness
---
The paper states this without proof. The evident argument: the upper bound is Theorem 6.1;
the lower bound of Theorem 5.1 carries over, as the problem for `{⪯₁, ⪯₂}` reduces to the
problem for `{⪯₁, S₁, ⪯₂}`.
-/
theorem ExpspaceCompleteness.two_orders_one_succ_complete :
    Complete EXPSPACE (finSatProblem {OrdSym.le 1, OrdSym.succ 1, OrdSym.le 2}) := by
  -- paper: "Together, Items 2 and 3 make FO²[{⪯₁, ⪯₂}] and FO²[{⪯₁, S₁, ⪯₂}]
  -- ExpSpace-complete"
  have hupper : finSatProblem {OrdSym.le 1, OrdSym.succ 1, OrdSym.le 2} ∈ EXPSPACE :=
    Lax238815Proofs.ExpspaceCompleteness.step1
  -- paper (Item 2): "Finite satisfiability of FO²[{⪯₁, ⪯₂}] is ExpSpace-hard, already without
  -- auxiliary binary symbols (Theorem 5.1)"
  have hhard₀ : Hard EXPSPACE (finSatProblem {OrdSym.le 1, OrdSym.le 2}) :=
    Lax238815Proofs.ExpspaceCompleteness.step2
  -- not in the paper: the problem for `{⪯₁, ⪯₂}` reduces to the problem for `{⪯₁, S₁, ⪯₂}`
  have hred : Reduces (finSatProblem {OrdSym.le 1, OrdSym.le 2})
      (finSatProblem {OrdSym.le 1, OrdSym.succ 1, OrdSym.le 2}) :=
    Lax238815Proofs.ExpspaceCompleteness.step4
  -- hardness for `ExpSpace` transfers along the reduction `hred`
  have hhard : Hard EXPSPACE (finSatProblem {OrdSym.le 1, OrdSym.succ 1, OrdSym.le 2}) :=
    Lax238815Proofs.PolyTimeClosure.Hard.of_reduces hhard₀ hred
  exact ⟨hupper, hhard⟩

/--
---
conclusion: Lax238815.ExpspaceCompleteness.two_orders_one_succ_complete_unary
assumptions:
  - Lax238815.ExpspaceMembership.expspace_membership
  - Lax238815.ExpspaceHardness.expspace_hardness_unary
---
The paper states this without proof. The evident argument: the upper bound of Theorem 6.1
carries over, as the restricted problem for `{⪯₁, S₁, ⪯₂}` reduces to the unrestricted one; the
lower bound of Theorem 5.1 over signatures without auxiliary non-unary predicates or constant
symbols carries over, as the restricted problem for `{⪯₁, ⪯₂}` reduces to the restricted
problem for `{⪯₁, S₁, ⪯₂}`.
-/
theorem ExpspaceCompleteness.two_orders_one_succ_complete_unary :
    Complete EXPSPACE (unaryFinSatProblem {OrdSym.le 1, OrdSym.succ 1, OrdSym.le 2}) := by
  -- paper: "Together, Items 2 and 3 make FO²[{⪯₁, ⪯₂}] and FO²[{⪯₁, S₁, ⪯₂}]
  -- ExpSpace-complete"
  have hsat : finSatProblem {OrdSym.le 1, OrdSym.succ 1, OrdSym.le 2} ∈ EXPSPACE :=
    Lax238815Proofs.ExpspaceCompleteness.step1
  -- not in the paper: the restricted problem reduces to the unrestricted one
  have hred : Reduces (unaryFinSatProblem {OrdSym.le 1, OrdSym.succ 1, OrdSym.le 2})
      (finSatProblem {OrdSym.le 1, OrdSym.succ 1, OrdSym.le 2}) :=
    Lax238815Proofs.ExpspaceCompleteness.step6 {OrdSym.le 1, OrdSym.succ 1, OrdSym.le 2}
  -- not in the paper: `ExpSpace` is closed under polynomial-time reductions
  have hupper : unaryFinSatProblem {OrdSym.le 1, OrdSym.succ 1, OrdSym.le 2} ∈ EXPSPACE :=
    Lax238815Proofs.ExpspaceClosure.mem_EXPSPACE_of_reduces hred hsat
  -- paper (Item 2): "Finite satisfiability of FO²[{⪯₁, ⪯₂}] is ExpSpace-hard, already without
  -- auxiliary binary symbols (Theorem 5.1)"
  have hhard₀ : Hard EXPSPACE (unaryFinSatProblem {OrdSym.le 1, OrdSym.le 2}) :=
    Lax238815Proofs.ExpspaceCompleteness.step3
  -- not in the paper: the restricted problem for `{⪯₁, ⪯₂}` reduces to the restricted problem
  -- for `{⪯₁, S₁, ⪯₂}`
  have hred' : Reduces (unaryFinSatProblem {OrdSym.le 1, OrdSym.le 2})
      (unaryFinSatProblem {OrdSym.le 1, OrdSym.succ 1, OrdSym.le 2}) :=
    Lax238815Proofs.ExpspaceCompleteness.step5
  -- hardness for `ExpSpace` transfers along the reduction `hred'`
  have hhard : Hard EXPSPACE (unaryFinSatProblem {OrdSym.le 1, OrdSym.succ 1, OrdSym.le 2}) :=
    Lax238815Proofs.PolyTimeClosure.Hard.of_reduces hhard₀ hred'
  exact ⟨hupper, hhard⟩

end Lax238815Proofs
