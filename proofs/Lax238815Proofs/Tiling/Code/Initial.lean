import Lax238815Proofs.Tiling.Code.Unary

/-!
# The conjuncts of the initial condition

The sentence of a bounded tiling instance `c` has, for every letter of `c`, a conjunct
`initial m i a` that depends on the letter `a` and on its position `i`; the position enters
through the formula `equals`, which reads the `m` lowest binary digits of `i`. If `m` is the
value of a polynomial at the length of `c`, then the tokens of all these conjuncts, each
after the token of the conjunction, are computable in polynomial time from `c`
(`polyTime_initialConjuncts`): the word `c` is read letter by letter with a binary counter of
`m` digits, and at every letter the conjunct is written from the letter and the counter.
-/

namespace Lax238815Proofs.Tiling

open Lax238815.Syntax Lax238815.SentenceCodes Lax238815.BoundedTiling
open Lax238815.PolynomialTime
open Lax238815Proofs.PolyTimeBasics Lax238815Proofs.PolyTimeClosure
open Lax238815Proofs.PolyTimeIteration

attribute [local instance] tokenFintype

/-- One block of the tokens of `equals`, for `tag < 4`: the token of the conjunction followed
by the tokens of the literal saying that the digit with index `|u|` of the family `tag` at
the variable `v` has the value `b`. -/
def equalsBlock (tag : ℕ) (v : Var) (b : Bool) (u : List Unit) : List Token :=
  Token.and :: ((if b then [] else [Token.neg]) ++
    (atomPrefix tag ++ (u.map (fun _ => Token.one) ++ atomSuffix v)))

/-- The tokens of `equals` for the family `tag < 4` at the variable `v`, computed from the
word `s` of the digits of the number: one block for every digit, and the token of `⊤`. -/
def equalsTokens (tag : ℕ) (v : Var) (s : List Bool) : List Token :=
  s.zipIdx.flatMap (fun p => equalsBlock tag v p.1 (List.replicate p.2 ())) ++ [Token.verum]

/-- For `tag < 4`, the tokens of `equals (name tag) m i v` are computed from the `m` lowest
digits of `i`. -/
theorem tokens_equals (tag m i : ℕ) (h : tag < 4) (v : Var) :
    tokens (equals (name tag) m i v) = equalsTokens tag v (digits m i) := by
  rw [equals, tokens_bigAnd, equalsTokens, zipIdx_digits, List.flatMap_map, List.flatMap_map]
  congr 1
  refine List.flatMap_congr fun b _ => ?_
  by_cases hb : i.testBit b <;> simp [hb, equalsBlock, tokens, tokens_digit tag b h]

/-- The tokens of `equals` are computable in polynomial time from the word of the digits. -/
theorem polyTime_equalsTokens (tag : ℕ) (v : Var) : PolyTime (equalsTokens tag v) := by
  refine polyTime_append_const (polyTime_flatMap_zipIdx (h := equalsBlock tag v) (fun b => ?_)
    polyTime_id) [Token.verum]
  exact polyTime_cons Token.and (polyTime_const_append _ (polyTime_const_append _
    (polyTime_append_const (polyTime_map fun _ => Token.one) _)))

/-- The token of the conjunction followed by the tokens of the conjunct of the initial
condition for a letter `a`, computed from the word `s` of the digits of the position of the
letter; the number of bits is the length of `s`. -/
def initialBlock (a : ℕ) (s : List Bool) : List Token :=
  [Token.and, Token.all, Token.x, Token.or, Token.neg, Token.and] ++
    (equalsTokens 0 .x s ++ (tokens (zero yName s.length .x) ++ tokens (col a .x)))

/-- On the `m` lowest digits of `i`, the block is the token of the conjunction followed by
the tokens of the conjunct `initial m i a`. -/
theorem initialBlock_digits (m i a : ℕ) :
    initialBlock a (digits m i) = Token.and :: tokens (initial m i a) := by
  have h : tokens (equals xName m i .x) = equalsTokens 0 .x (digits m i) :=
    tokens_equals 0 m i (by norm_num) .x
  simp [initialBlock, initial, tokens_imp, tokens, h, varToken]

/-- The block of a letter is computable in polynomial time from the word of the digits. -/
theorem polyTime_initialBlock (a : ℕ) : PolyTime (initialBlock a) :=
  polyTime_const_append _ (polyTime_append (polyTime_equalsTokens 0 .x)
    (polyTime_append_const (unaryPoly_zero (tag := 1) (by norm_num) .x).comp_length _))

/-- The tokens of the conjuncts of the initial condition `c`, each after the token of the
conjunction, are computable in polynomial time from `c`, for a number of bits that is a
polynomial in the length of `c`. -/
theorem polyTime_initialConjuncts {k : ℕ} (q : Polynomial ℕ) :
    PolyTime (fun c : List (Fin k) =>
      (c.zipIdx.map fun p => initial (q.eval c.length) p.2 p.1).flatMap
        fun φ => Token.and :: tokens φ) := by
  refine polyTime_of_eq (polyTime_mapAccum (update := fun _ s => incr s)
    (emit := fun (a : Fin k) s => initialBlock a s) (fun _ => polyTime_incr)
    (fun a => polyTime_initialBlock a) polyTime_id (polyTime_replicate_eval q false) (q := q) ?_)
    fun c => ?_
  · intro c j _
    rw [foldl_const_eq_iterate incr, iterate_incr, length_digits]
  · rw [id, mapAccum_snd_zipIdx incr, List.flatMap_map]
    refine List.flatMap_congr fun p _ => ?_
    rw [iterate_incr, initialBlock_digits]

end Lax238815Proofs.Tiling
