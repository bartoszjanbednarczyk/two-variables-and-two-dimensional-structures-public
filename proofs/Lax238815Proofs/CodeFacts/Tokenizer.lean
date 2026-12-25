import Mathlib.Computability.Primrec.List
import Lax238815Proofs.CodeFacts.Readability

/-!
# Splitting a word into tokens

A word is split into tokens by reading it in blocks of five bits; blocks that write no
token and bits left over at the end are dropped. On the code of a formula this returns the
tokens of the formula. With the tokens numbered as in their definition, the splitting is a
primitive recursive function.

The numbering of the tokens, their finiteness and the decidability of their equality are
not instances: the modules that work with primitive recursive functions on tokens turn them
on locally.
-/

namespace Lax238815Proofs.CodeFacts

open Lax434930.PolynomialTime Lax238815.Syntax Lax238815.SentenceCodes

/-- The number of a token, as a number below seventeen. -/
def tokenIdx (t : Token) : Fin 17 := ⟨t.index, by cases t <;> simp [Token.index]⟩

/-- The tokens correspond to the numbers below seventeen. -/
def tokenEquiv : Token ≃ Fin 17 where
  toFun := tokenIdx
  invFun i := allTokens[i.val]?.getD Token.stop
  left_inv t := by cases t <;> rfl
  right_inv := by decide

/-- The numbering of the tokens by their numbers. -/
abbrev tokenPrimcodable : Primcodable Token := Primcodable.ofEquiv (Fin 17) tokenEquiv

/-- There are finitely many tokens. -/
theorem tokenFinite : Finite Token := Finite.of_equiv _ tokenEquiv.symm

/-- Whether two tokens are equal can be computed: compare their numbers. -/
@[instance_reducible] def tokenDecEq : DecidableEq Token := fun a b =>
  decidable_of_iff (tokenIdx a = tokenIdx b) tokenEquiv.injective.eq_iff

attribute [local instance] tokenPrimcodable tokenFinite

/-- The first token of a fixed list whose five bits are a given block is a primitive
recursive function of the block. -/
theorem find_bits_primrec (L : List Token) :
    Primrec fun l : Word => L.find? fun t => decide (t.bits = l) := by
  induction L with
  | nil => exact Primrec.const none
  | cons a L ih =>
    have hc : PrimrecPred fun l : Word => a.bits = l :=
      Primrec.eq.comp (Primrec.const a.bits) Primrec.id
    refine (Primrec.ite hc (Primrec.const (some a)) ih).of_eq fun l => ?_
    by_cases h : a.bits = l <;> simp [h]

/-- The token written by a block of bits is a primitive recursive function of the block. -/
theorem tokenOf_primrec : Primrec tokenOf :=
  find_bits_primrec allTokens

/-- The five bits of a token are a primitive recursive function of the token. -/
theorem bits_primrec : Primrec Token.bits :=
  Primrec.dom_finite _

/-- One step of the splitting of a word into tokens. The state consists of the bits of the
current block read so far and of the tokens found; the fifth bit of a block closes it. -/
def toksStep (s : Word × List Token) (b : Bool) : Word × List Token :=
  if s.1.length = 4 then
    ([], match tokenOf (s.1 ++ [b]) with
      | some t => s.2 ++ [t]
      | none => s.2)
  else (s.1 ++ [b], s.2)

/-- The tokens written by the blocks of five bits of a word. -/
def toks (w : Word) : List Token := (w.foldl toksStep ([], [])).2

/-- Reading the five bits of a token at the beginning of a block adds the token to the
tokens found. -/
theorem foldl_toksStep_bits (t : Token) (out : List Token) (w : Word) :
    (t.bits ++ w).foldl toksStep ([], out) = w.foldl toksStep ([], out ++ [t]) := by
  have h : ∀ a b c d e : Bool, ([a, b, c, d, e] ++ w).foldl toksStep ([], out) =
      w.foldl toksStep ([], match tokenOf [a, b, c, d, e] with
        | some t => out ++ [t]
        | none => out) := fun a b c d e => rfl
  have hb : t.bits = [t.index.testBit 4, t.index.testBit 3, t.index.testBit 2,
      t.index.testBit 1, t.index.testBit 0] := rfl
  rw [hb, h, ← hb, tokenOf_bits]

/-- Reading the bits of a list of tokens at the beginning of a block adds the tokens to the
tokens found. -/
theorem foldl_toksStep_flatMap (ts out : List Token) :
    (ts.flatMap Token.bits).foldl toksStep ([], out) = ([], out ++ ts) := by
  induction ts generalizing out with
  | nil => simp
  | cons t ts ih => rw [List.flatMap_cons, foldl_toksStep_bits, ih, List.append_assoc]; rfl

/-- Splitting the word that writes a list of tokens returns the list. -/
theorem toks_flatMap_bits (ts : List Token) : toks (ts.flatMap Token.bits) = ts := by
  rw [toks, foldl_toksStep_flatMap, List.nil_append]

/-- Splitting the code of a formula returns the tokens of the formula. -/
theorem toks_code (φ : Formula ℕ ℕ) : toks (code φ) = tokens φ :=
  toks_flatMap_bits _

/-- One step of the splitting of a word into tokens is primitive recursive. -/
theorem toksStep_primrec : Primrec₂ toksStep := by
  have hbuf : Primrec fun p : (Word × List Token) × Bool => p.1.1 ++ [p.2] :=
    Primrec.list_append.comp (Primrec.fst.comp Primrec.fst)
      (Primrec.list_cons.comp Primrec.snd (Primrec.const []))
  have hout : Primrec₂ fun (p : (Word × List Token) × Bool) (t : Token) => p.1.2 ++ [t] :=
    Primrec.list_append.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
      (Primrec.list_cons.comp Primrec.snd (Primrec.const []))
  have hcase : Primrec fun p : (Word × List Token) × Bool =>
      Option.casesOn (motive := fun _ => List Token) (tokenOf (p.1.1 ++ [p.2])) p.1.2
        fun t => p.1.2 ++ [t] :=
    Primrec.option_casesOn (tokenOf_primrec.comp hbuf) (Primrec.snd.comp Primrec.fst) hout
  have hcond : PrimrecPred fun p : (Word × List Token) × Bool => p.1.1.length = 4 :=
    Primrec.eq.comp (Primrec.list_length.comp (Primrec.fst.comp Primrec.fst)) (Primrec.const 4)
  refine (Primrec.ite hcond ((Primrec.const []).pair hcase)
    (hbuf.pair (Primrec.snd.comp Primrec.fst))).of_eq fun p => ?_
  unfold toksStep
  cases tokenOf (p.1.1 ++ [p.2]) <;> rfl

/-- The splitting of a word into tokens is primitive recursive. -/
theorem toks_primrec : Primrec toks :=
  Primrec.snd.comp
    (Primrec.list_foldl Primrec.id (Primrec.const (([] : Word), ([] : List Token)))
      (toksStep_primrec.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂)

end Lax238815Proofs.CodeFacts
