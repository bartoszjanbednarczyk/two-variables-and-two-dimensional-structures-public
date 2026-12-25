import Lax238815.AlternatingTime
import Lax238815Proofs.Alternation.TimeInSpace
import Lax238815Proofs.Alternation.SpaceInTime.Main

/-!
# Alternating exponential time is exponential space

The equality `AExpTime = ExpSpace`, for alternating Turing machines with a single tape and
for deterministic machines with a read-only input tape and one work tape. It is Corollary 3.6
of Chandra, Kozen and Stockmeyer (*Alternation*, J. ACM 28(1), 1981), obtained from two of
their theorems at exponential bounds. By Theorem 3.2, alternating time `t` is contained in
deterministic space of the order of `t`, by a depth-first evaluation of the computation tree
that keeps one configuration and the path to it. By Theorem 3.1, nondeterministic space `s` is
contained in alternating time of the order of `s²`, by guessing a midpoint configuration and
checking both halves of a computation universally.
-/

namespace Lax238815Proofs

open Lax238815.DecisionProblems Lax238815.AlternatingTime

/--
---
conclusion: Lax238815.AlternatingTime.alternating_time
---
The inclusion `AExpTime ⊆ ExpSpace` is `Lax238815Proofs.Alternation.aexptime_subset_expspace`,
and the inclusion `ExpSpace ⊆ AExpTime` is
`Lax238815Proofs.Alternation.expspace_subset_aexptime`.
-/
theorem AlternatingTime : AEXPTIME = EXPSPACE :=
  Set.Subset.antisymm Alternation.aexptime_subset_expspace Alternation.expspace_subset_aexptime

end Lax238815Proofs
