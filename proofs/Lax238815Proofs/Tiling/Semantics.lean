import Lax238815Proofs.Tiling.Semantics.Bits
import Lax238815Proofs.Tiling.Semantics.Wellformed
import Lax238815Proofs.Tiling.Semantics.Eval
import Lax238815Proofs.Tiling.Semantics.Model
import Lax238815Proofs.Tiling.Semantics.Tiling
import Lax238815Proofs.Tiling.Semantics.Corollaries

/-!
# Correctness of the sentence of a bounded tiling instance

Let `T` be a tiling system with the colours `0, …, k - 1`, let `m` be a number and `c` a word
of colours. The sentence `tilingSentence T m c` of `Lax238815Proofs.Tiling.Sentence` is a
sentence of the two-variable fragment without distinguished symbols
(`tilingSentence_mem_FO2`), with unary predicates only and without constants
(`tilingSentence_unaryAuxiliary`). Its negation is again a sentence of the two-variable
fragment without distinguished symbols and without the predicate name `0`
(`neg_tilingSentence_mem_FO2`, `zero_notMem_preds_neg`), and the implication from its double
negation to `psiMax 0` is a sentence of the two-variable fragment over the distinguished symbol
`⪯₁` (`invSentence_mem_FO2`).

If `c` is shorter than `2 ^ m`, then a tiling of the grid of side `2 ^ m` with initial
condition `c` gives a finite model of the sentence with at least two elements
(`exists_model_of_tiling`). Conversely, for every `m` and `c`, every structure in which the
sentence holds, finite or not, gives such a tiling (`tiling_of_model`).
Hence, for `c` shorter than `2 ^ m`, the sentence has a finite model if and only if the grid
has such a tiling (`finSat_tilingSentence_iff`).

Let `q` be a polynomial with `n ≤ q(n)` for all `n`, and `m = q(|c|)`. Then the sentence is
finitely satisfiable exactly for the positive instances `c` of the bounded tiling problem
with grids of side `2 ^ q(n)` (`finSat_iff`, `mem_finSatProblem_iff`), also within the problem
over signatures without auxiliary non-unary predicates or constant symbols
(`mem_unaryFinSatProblem_iff`), and its negation is valid over finite structures with at
least two elements exactly for the negative ones (`validAtLeastTwo_neg_iff`,
`mem_validityProblem_iff`).
-/
