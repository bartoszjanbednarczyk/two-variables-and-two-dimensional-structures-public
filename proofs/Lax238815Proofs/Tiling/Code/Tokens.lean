import Lax238815.SentenceCodes
import Lax238815Proofs.Tiling.Sentence
import Lax238815Proofs.CodeFacts.Tokenizer
import Lax238815Proofs.PolyTimeIteration

/-!
# The tokens of the building blocks of the tiling sentence

The tokens of the formulas of which the sentence of a bounded tiling instance consists, as
explicit lists. The names of the predicates were chosen such that the `i`-th name of a family
`tag < 4` is written with three digits fixed by the family (the two digits of `tag` and a
one) followed by `i` ones (`bits_name`); so an atom of such a family is a fixed frame around
its index written in unary (`tokens_digit`).

Four facts of this file are general facts about tokens and binary numerals, not specific to
tilings: there are finitely many tokens (`tokenFintype`); the word of `n` ones writes the
number `2 ^ n - 1` (`binValue_replicate_true`); the tokens of a conjunction of a list of
formulas are the tokens of its members, each after the token of the conjunction, followed by
the token of `⊤` (`tokens_bigAnd`); and the tokens of an implication are those of the
disjunction of the negated premise and the conclusion (`tokens_imp`).
-/

namespace Lax238815Proofs.Tiling

open Lax238815.Syntax Lax238815.SentenceCodes
open Lax238815Proofs.PolyTimeIteration

/-- There are finitely many tokens, namely 17: a general fact about the coding of sentences,
not specific to tilings. This is not an instance: the modules that need it turn it on
locally. -/
@[instance_reducible] def tokenFintype : Fintype Token :=
  Fintype.ofEquiv (Fin 17) CodeFacts.tokenEquiv.symm

/-- The word of `n` ones writes the number `2 ^ n - 1`: a general fact about binary numerals,
not specific to tilings. -/
theorem binValue_replicate_true (n : ℕ) : binValue (List.replicate n true) = 2 ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have := Nat.one_le_two_pow (n := n)
    rw [List.replicate_succ, binValue_cons, ih, pow_succ]
    simp only [Bool.toNat_true]
    omega

/-- The binary digits of the `i`-th name of the family `tag`, for `tag < 4`, the least
significant one first: the two digits of `tag`, a one, and `i` further ones. -/
theorem bits_name (tag i : ℕ) (h : tag < 4) :
    Nat.bits (name tag i) = [tag.testBit 0, tag.testBit 1, true] ++ List.replicate i true := by
  have hv : name tag i
      = binValue (([tag.testBit 0, tag.testBit 1] ++ List.replicate i true) ++ [true]) := by
    have h2 := Nat.one_le_two_pow (n := i)
    rw [List.append_assoc, ← List.replicate_succ', binValue_append, binValue_replicate_true,
      pow_succ, name]
    interval_cases tag <;> simp [Nat.testBit] <;> omega
  rw [hv, bits_binValue_append_true, List.append_assoc, ← List.replicate_succ',
    List.replicate_succ]
  rfl

/-- The tokens of an atom of the family `tag`, for `tag < 4`, that precede the ones of its
index: the token of a predicate, the two digits of `tag`, and a one. -/
def atomPrefix (tag : ℕ) : List Token :=
  [Token.rel, CodeFacts.digit (tag.testBit 0), CodeFacts.digit (tag.testBit 1), Token.one]

/-- The tokens of an atom at the variable `v` that follow the ones of its index: the end of
the name, the variable, and the end of the list of arguments. -/
def atomSuffix (v : Var) : List Token := [Token.stop, varToken v, Token.stop]

/-- The tokens of the `i`-th name of the family `tag`, for `tag < 4`: the two digits of
`tag`, a one, `i` further ones, and the end of the name. -/
theorem numTokens_name (tag i : ℕ) (h : tag < 4) :
    numTokens (name tag i) =
      [CodeFacts.digit (tag.testBit 0), CodeFacts.digit (tag.testBit 1), Token.one] ++
        (List.replicate i Token.one ++ [Token.stop]) := by
  simp [numTokens, bits_name tag i h, CodeFacts.digit]

/-- The tokens of the atom `P(v)`: the token of a predicate, the name `P`, the variable `v`,
and the end of the list of arguments. -/
theorem tokens_unary (P : ℕ) (v : Var) :
    tokens (unary P v) = Token.rel :: (numTokens P ++ [varToken v, Token.stop]) :=
  rfl

/-- The tokens of the atom of the `i`-th predicate of the family `tag`, for `tag < 4`: a
fixed frame around `i` ones. -/
theorem tokens_digit (tag i : ℕ) (h : tag < 4) (v : Var) :
    tokens (digit (name tag) i v) =
      atomPrefix tag ++ (List.replicate i Token.one ++ atomSuffix v) := by
  simp [digit, tokens_unary, numTokens_name tag i h, atomPrefix, atomSuffix]

/-- The tokens of a conjunction of a list of formulas: the tokens of its members, each after
the token of the conjunction, followed by the token of `⊤`. A general fact about tokens, not
specific to tilings. -/
theorem tokens_bigAnd (l : List (Formula ℕ ℕ)) :
    tokens (Formula.bigAnd l) = l.flatMap (fun φ => Token.and :: tokens φ) ++ [Token.verum] := by
  induction l with
  | nil => rfl
  | cons φ l ih => simp [Formula.bigAnd, tokens, ih]

/-- The tokens of an implication: those of the disjunction of the negated premise and the
conclusion. A general fact about tokens, not specific to tilings. -/
theorem tokens_imp (φ ψ : Formula ℕ ℕ) :
    tokens (Formula.imp φ ψ) = Token.or :: Token.neg :: (tokens φ ++ tokens ψ) :=
  rfl

end Lax238815Proofs.Tiling
