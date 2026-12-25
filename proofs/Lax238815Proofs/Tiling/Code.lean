import Lax238815.InvarianceReduction
import Lax238815Proofs.Tiling.Code.Initial

/-!
# The code of the sentence of a bounded tiling instance is computable in polynomial time

For a tiling system `T` with the colours `0, …, k - 1` and a polynomial `q`, the code of the
sentence `tilingSentence T (q.eval |c|) c` is computable in polynomial time from the word
`c` of colours (`polyTime_code_tilingSentence`). So are the code of its negation
(`polyTime_code_neg_tilingSentence`) and the code of the sentence `(¬¬φ) → ψ_<` built from
this sentence `φ` (`polyTime_code_invSentence`), where `ψ_<` is the sentence `psiMax 0`: there
is a largest element for `⪯₁`, and it satisfies the predicate `0`.

The modules of this development:

* `Code.Tokens`: the tokens of the building blocks of the sentence, as explicit lists; the
  index of a predicate is written in unary;
* `Code.Indexed`: writing a block for every position of a word, and a binary counter of
  fixed length (general facts, not specific to tilings);
* `Code.Unary`: the conjuncts that depend on the number of bits only;
* `Code.Initial`: the conjuncts of the initial condition.

No machine is built here: all functions are composed from the closure properties of the
functions computable in polynomial time.
-/

namespace Lax238815Proofs.Tiling

open Lax238815.Syntax Lax238815.SentenceCodes Lax238815.BoundedTiling
open Lax238815.PolynomialTime Lax238815.InvarianceReduction
open Lax238815Proofs.PolyTimeBasics Lax238815Proofs.PolyTimeClosure
open Lax238815Proofs.PolyTimeIteration

attribute [local instance] tokenFintype

variable {k : ℕ}

/-- The tokens of the sentence of an instance: those of the conjuncts that depend on the
number of bits only and those of the conjuncts of the initial condition, each after the token
of the conjunction, and the token of `⊤`. -/
theorem tokens_tilingSentence (T : TilingSystem (Fin k)) (m : ℕ) (c : List (Fin k)) :
    tokens (tilingSentence T m c) =
      ((fixedConjuncts T m).flatMap fun φ => Token.and :: tokens φ) ++
        (((c.zipIdx.map fun p => initial m p.2 p.1).flatMap fun φ => Token.and :: tokens φ) ++
          [Token.verum]) := by
  rw [tilingSentence, tokens_bigAnd, conjuncts, ← fixedConjuncts, List.flatMap_append,
    List.append_assoc]

/-- The tokens of the sentence of the instance `c`, for a number of bits that is a polynomial
in the length of `c`, are computable in polynomial time. -/
theorem polyTime_tokens_tilingSentence (T : TilingSystem (Fin k)) (q : Polynomial ℕ) :
    PolyTime (fun c : List (Fin k) => tokens (tilingSentence T (q.eval c.length) c)) := by
  have h₁ : PolyTime (fun c : List (Fin k) =>
      (fixedConjuncts T (q.eval c.length)).flatMap fun φ => Token.and :: tokens φ) :=
    polyTime_of_eq (polyTime_comp (polyTime_replicate_eval q ()) (polyTime_fixedConjuncts T))
      fun c => by simp
  exact polyTime_of_eq
    (polyTime_append h₁ (polyTime_append_const (polyTime_initialConjuncts q) [Token.verum]))
    fun c => (tokens_tilingSentence T _ c).symm

/-- The code of the sentence of the instance `c`, for a number of bits that is a polynomial
in the length of `c`, is computable in polynomial time. -/
theorem polyTime_code_tilingSentence (T : TilingSystem (Fin k)) (q : Polynomial ℕ) :
    PolyTime (fun c : List (Fin k) => code (tilingSentence T (q.eval c.length) c)) :=
  polyTime_flatMap_comp (polyTime_tokens_tilingSentence T q) Token.bits

/-- The code of the negation of the sentence of the instance `c`, for a number of bits that
is a polynomial in the length of `c`, is computable in polynomial time. -/
theorem polyTime_code_neg_tilingSentence (T : TilingSystem (Fin k)) (q : Polynomial ℕ) :
    PolyTime (fun c : List (Fin k) =>
      code (Formula.neg (tilingSentence T (q.eval c.length) c))) :=
  polyTime_of_eq (polyTime_const_append Token.neg.bits (polyTime_code_tilingSentence T q))
    fun c => by simp [code, tokens]

/-- The code of the sentence `(¬¬φ) → ψ_<` is computable in polynomial time. Here `φ` is the
sentence of the instance `c`, for a number of bits that is a polynomial in the length of `c`,
and `ψ_<` says that there is a largest element for `⪯₁` and that it satisfies the predicate
`0`. -/
theorem polyTime_code_invSentence (T : TilingSystem (Fin k)) (q : Polynomial ℕ) :
    PolyTime (fun c : List (Fin k) =>
      code (Formula.imp (.neg (.neg (tilingSentence T (q.eval c.length) c))) (psiMax 0))) :=
  polyTime_of_eq
    (polyTime_const_append ([Token.or, Token.neg, Token.neg, Token.neg].flatMap Token.bits)
      (polyTime_append_const (polyTime_code_tilingSentence T q) (code (psiMax 0))))
    fun c => by simp [code, tokens, tokens_imp]

end Lax238815Proofs.Tiling
