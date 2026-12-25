import Lax238815.FixedWitnesses
import Lax238815.OneOrderOneSucc

/-!
---
title: An axiom that forces the foreign successor to be the successor of the order
type: observation
---
The axiom $\forall x \forall y\, (\mathrm{S}_2(x, y) \to x \preceq_1 y)$ forces
$\mathrm{S}_2$ to be the successor of $\preceq_1$. As a consequence, the theorem
on one order and one foreign successor reproves $\mathrm{NExpTime}$-completeness
of $\mathrm{FO}^2[\{\preceq, \mathrm{S}\}]$.

That the axiom forces the successor says: in every finite non-empty structure
that is ordered with respect to $\{\preceq_1, \mathrm{S}_2\}$ and satisfies
the axiom, $\mathrm{S}_2$ is the successor relation of $\preceq_1$. In the
consequence, $\preceq$ and $\mathrm{S}$ are $\preceq_1$ and $\mathrm{S}_1$, the
problem is finite satisfiability, and sentences may contain constants and
predicates of any arity.
-/

namespace Lax238815.ForcedSuccessor

open Lax238815.Syntax Lax238815.Semantics Lax238815.OrderedStructures
open Lax238815.FixedWitnesses
open Lax238815.DecisionProblems Lax238815.PolynomialTime

/-- The axiom `∀x∀y (S₂(x, y) → x ⪯₁ y)`. -/
def succAxiom {ν κ : Type} : Formula ν κ :=
  .all .x (.all .y (Formula.imp (Formula.succ 2 Term.x Term.y) (Formula.le 1 Term.x Term.y)))

/-- The closing observation of Section 3. -/
axiom forced_successor {ν κ A : Type} [Finite A] [Nonempty A] (𝔄 : Struct ν κ A) :
    Ordered O 𝔄 → 𝔄.Models (succAxiom : Formula ν κ) →
      𝔄.ord (.succ 2) = succOf (𝔄.ord (.le 1))

/-- The consequence: finite satisfiability of `FO²[{⪯, S}]` is
`NExpTime`-complete. -/
axiom one_order_succ_complete :
    Complete NEXPTIME (finSatProblem {OrdSym.le 1, OrdSym.succ 1})

end Lax238815.ForcedSuccessor
