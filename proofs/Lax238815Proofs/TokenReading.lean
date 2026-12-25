import Lax238815.SentenceCodes
import Lax238815Proofs.CodeFacts.Readability
import Lax238815Proofs.PolyTimeClosure

/-!
# Tokens read from right to left, padded keys and lengths of codes

The tokens of a code are read from right to left, keeping the variables, digits and stops
read since the last atom or quantifier in a buffer. Names of predicates are written as keys of a
fixed length. This file provides:

* the buffer (`isBufTok`, `stepBuf`) and the split of the tokens of an atom into the token that
  ends its reading and the tokens read before it (`atomHead`, `atomTail`, `atomTokens_eq`); the
  tokens of numbers, of variables and of atoms whose terms are variables are kept
  (`isBufTok_numTokens`, `isBufTok_termTokens`, `isBufTok_atomTail`);
* the variables and the first number among the kept tokens (`tokVar`, `isOneTok`, `varsOf`,
  `digitsOf`; a number ends at the first stop token, `CodeFacts.isStopT`), with what they give
  on the tokens of numbers and of variables (`varsOf_numTokens`, `digitsOf_numTokens`,
  `varsOf_vars`, `terms_vars`), and the finite type of the two variables (`varFintype`);
* keys of names: the bits of a name, each after a one, padded with zeros to a fixed length,
  their length and how to read them back (`padKey`, `padKey_eq`, `length_padKey`, `unpadKey`,
  `unpadKey_padKey`), and the blocks of a word made of blocks of the same length
  (`take_drop_flatten`);
* lengths: the letters of both kinds of a word over a sum (`length_lefts_add_rights`), the code
  of a formula (`length_code_eq_five_mul`), the tokens of terms and of formulas, and the size of
  a formula against the number of its tokens and the length of its code (`one_le_termTokens`,
  `length_le_length_flatMap_termTokens`, `size_le_length_tokens`,
  `length_le_length_flatMap_bits`, `size_le_length_code`).
-/

namespace Lax238815Proofs.TokenReading

open Lax434930.PolynomialTime
open Lax238815.Syntax Lax238815.SentenceCodes
open Lax238815Proofs.PolyTimeClosure
open Lax238815Proofs.CodeFacts (isStopT digit digits numTokens_eq)

/-! ### The kept tokens -/

/-- The tokens kept until the end of an atom or quantifier. -/
def isBufTok : Token → Bool
  | .x | .y | .zero | .one | .stop => true
  | _ => false

/-- The tokens kept after a token: the variables, digits and stops read since the last atom
or quantifier. -/
def stepBuf (t : Token) (buf : List Token) : List Token :=
  match t with
  | .x | .y | .zero | .one | .stop => t :: buf
  | .ex | .all | .eq | .le | .succ | .rel => []
  | _ => buf

/-- The token that ends the reading of an atom from right to left. -/
def atomHead : Atom ℕ ℕ → Token
  | .eq _ _ => .eq
  | .ord (.le _) _ _ => .le
  | .ord (.succ _) _ _ => .succ
  | .rel _ _ => .rel

/-- The tokens of an atom after its first one. -/
def atomTail : Atom ℕ ℕ → List Token
  | .eq s t => termTokens s ++ termTokens t
  | .ord (.le i) s t => numTokens i ++ (termTokens s ++ termTokens t)
  | .ord (.succ i) s t => numTokens i ++ (termTokens s ++ termTokens t)
  | .rel P ts => numTokens P ++ (ts.flatMap termTokens ++ [Token.stop])

/-- The tokens of an atom are its head and its tail. -/
theorem atomTokens_eq (α : Atom ℕ ℕ) :
    atomTokens α = atomHead α :: atomTail α := by
  rcases α with _ | ⟨_ | _, _, _⟩ | _ <;> rfl

/-- The digits of a number are kept. -/
theorem isBufTok_numTokens (n : ℕ) : ∀ t ∈ numTokens n, isBufTok t = true := by
  intro t ht
  simp only [numTokens, List.mem_append, List.mem_map, List.mem_singleton] at ht
  rcases ht with ⟨b, -, rfl⟩ | rfl
  · cases b <;> rfl
  · rfl

/-- The token of a variable is kept. -/
theorem isBufTok_termTokens (v : Var) :
    ∀ t ∈ termTokens (Term.var v : Term ℕ), isBufTok t = true := by
  intro t ht
  simp only [termTokens, List.mem_singleton] at ht
  subst ht
  cases v <;> rfl

/-- The tail of an atom whose terms are variables is kept. -/
theorem isBufTok_atomTail (α : Atom ℕ ℕ)
    (h : ∀ t ∈ α.terms, ∃ v, t = Term.var v) : ∀ t ∈ atomTail α, isBufTok t = true := by
  have hterm : ∀ s ∈ α.terms, ∀ t ∈ termTokens s, isBufTok t = true := by
    intro s hs
    obtain ⟨v, rfl⟩ := h s hs
    exact isBufTok_termTokens v
  intro u hu
  rcases α with ⟨s, t⟩ | ⟨o, s, t⟩ | ⟨P, ts⟩
  · simp only [atomTail, List.mem_append] at hu
    rcases hu with hu | hu
    · exact hterm s (by simp [Atom.terms]) u hu
    · exact hterm t (by simp [Atom.terms]) u hu
  · have hu' : u ∈ numTokens (match o with | .le i => i | .succ i => i) ∨ u ∈ termTokens s ∨
        u ∈ termTokens t := by
      cases o <;> simpa [atomTail] using hu
    rcases hu' with hu | hu | hu
    · exact isBufTok_numTokens _ u hu
    · exact hterm s (by simp [Atom.terms]) u hu
    · exact hterm t (by simp [Atom.terms]) u hu
  · simp only [atomTail, List.mem_append, List.mem_flatMap, List.mem_singleton] at hu
    rcases hu with hu | ⟨s, hs, hu⟩ | rfl
    · exact isBufTok_numTokens _ u hu
    · exact hterm s hs u hu
    · rfl

/-! ### The variables and the digits of the kept tokens -/

/-- The two variables form a finite type. It is not an instance: a module that needs it switches
it on with `attribute [local instance]`. -/
@[instance_reducible] def varFintype : Fintype Var :=
  ⟨{.x, .y}, fun v => by cases v <;> simp⟩

/-- The variable of a token. -/
def tokVar : Token → Option Var
  | .x => some .x
  | .y => some .y
  | _ => none

/-- Whether a token is the digit one. -/
def isOneTok : Token → Bool
  | .one => true
  | _ => false

/-- The variables among the kept tokens. -/
def varsOf (buf : List Token) : List Var := buf.filterMap tokVar

/-- The first number among the kept tokens, as a list of bits. -/
def digitsOf (buf : List Token) : List Bool :=
  (buf.takeWhile (fun t => !isStopT t)).map isOneTok

/-- The digits of a number contain no variable: the variables of `numTokens n ++ r` are those
of `r`. -/
theorem varsOf_numTokens (n : ℕ) (r : List Token) :
    varsOf (numTokens n ++ r) = varsOf r := by
  simp only [varsOf, numTokens_eq, digits, List.append_assoc, List.filterMap_append,
    List.filterMap_map]
  have : ∀ l : List Bool, l.filterMap (tokVar ∘ digit) = [] := by
    intro l
    induction l with
    | nil => rfl
    | cons b l ih =>
      rw [List.filterMap_cons_none (by cases b <;> rfl)]
      exact ih
  rw [this]
  rfl

/-- The digits read at the start of the kept tokens of a number are its binary digits. -/
theorem digitsOf_numTokens (n : ℕ) (r : List Token) :
    digitsOf (numTokens n ++ r) = Nat.bits n := by
  simp only [digitsOf, numTokens, List.append_assoc, List.singleton_append]
  induction Nat.bits n with
  | nil => rfl
  | cons b l ih => cases b <;> simpa [isStopT, isOneTok] using ih

/-- The variables of the tokens of a list of variables are that list. -/
theorem varsOf_vars (vs : List Var) :
    varsOf ((vs.map Term.var : List (Term ℕ)).flatMap termTokens) = vs := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    simp only [List.map_cons, List.flatMap_cons, varsOf, List.filterMap_append] at ih ⊢
    rw [ih]
    cases v <;> rfl

/-- A list of terms that are variables is a list of variables. -/
theorem terms_vars (ts : List (Term ℕ)) (h : ∀ t ∈ ts, ∃ v, t = Term.var v) :
    ∃ vs : List Var, ts = vs.map Term.var := by
  induction ts with
  | nil => exact ⟨[], rfl⟩
  | cons t ts ih =>
    obtain ⟨v, rfl⟩ := h t List.mem_cons_self
    obtain ⟨vs, rfl⟩ := ih fun u hu => h u (List.mem_cons_of_mem _ hu)
    exact ⟨v :: vs, rfl⟩

/-! ### Keys of names -/

/-- The key of a name of `L` bits at most: its bits, each after a one, padded with zeros. -/
def padKey (L : ℕ) (k : List Bool) : Word :=
  (k.flatMap (fun d => [true, d]) ++ List.replicate (2 * L) false).take (2 * L)

/-- The key of a name of at most `L` bits is its bits, each after a one, followed by zeros. -/
theorem padKey_eq (L : ℕ) (k : List Bool) (hk : k.length ≤ L) :
    padKey L k = k.flatMap (fun d => [true, d]) ++ List.replicate (2 * L - 2 * k.length) false := by
  have hlen : (k.flatMap (fun d => [true, d])).length = 2 * k.length := by
    simp [List.length_flatMap, Nat.mul_comm]
  rw [padKey, List.take_append, List.take_of_length_le (by omega), hlen,
    List.take_replicate]
  congr 2
  omega

/-- The key padded to `L` has `2 * L` letters. -/
theorem length_padKey (L : ℕ) (k : List Bool) : (padKey L k).length = 2 * L := by
  simp [padKey]

/-- The bits of a key, read back. -/
def unpadKey : Word → List Bool
  | true :: d :: r => d :: unpadKey r
  | _ => []

/-- Reading back the key of a name of at most `L` bits gives its bits. -/
theorem unpadKey_padKey (L : ℕ) (k : List Bool) (hk : k.length ≤ L) :
    unpadKey (padKey L k) = k := by
  rw [padKey_eq L k hk]
  generalize 2 * L - 2 * k.length = m
  induction k with
  | nil => cases m <;> rfl
  | cons d k ih => simp [unpadKey, ih (by simp at hk; omega)]

/-- In a list of blocks of `E` letters, the `E` letters from place `i * E` on are the `i`-th
block (`[]` beyond the end). -/
theorem take_drop_flatten {α : Type} (E : ℕ) (l : List (List α))
    (hl : ∀ x ∈ l, x.length = E) (i : ℕ) :
    ((l.flatten).drop (i * E)).take E = l.getD i [] := by
  induction l generalizing i with
  | nil => simp
  | cons x l ih =>
    have hx := hl x List.mem_cons_self
    cases i with
    | zero =>
      simp only [Nat.zero_mul, List.drop_zero, List.flatten_cons, List.getD_cons_zero]
      exact List.take_left' hx
    | succ i =>
      rw [List.flatten_cons, Nat.succ_mul, Nat.add_comm, ← List.drop_drop,
        List.drop_left' hx, ih fun y hy => hl y (List.mem_cons_of_mem _ hy)]
      rfl

/-! ### Lengths -/

/-- The letters of the two kinds add up to the length of the word. -/
theorem length_lefts_add_rights {α β : Type} (u : List (α ⊕ β)) :
    (lefts u).length + (rights u).length = u.length := by
  induction u with
  | nil => rfl
  | cons x u ih => cases x <;> simp <;> omega

/-- The code has five bits per token. -/
theorem length_code_eq_five_mul (φ : Formula ℕ ℕ) : (code φ).length = 5 * (tokens φ).length := by
  rw [code, List.length_flatMap]
  simp [CodeFacts.bits_length, Nat.mul_comm]

/-- A term has at least one token. -/
theorem one_le_termTokens (t : Term ℕ) : 1 ≤ (termTokens t).length := by
  cases t <;> simp [termTokens]

/-- A list of terms has at least as many tokens as terms. -/
theorem length_le_length_flatMap_termTokens (ts : List (Term ℕ)) :
    ts.length ≤ (ts.flatMap termTokens).length := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    have ht := one_le_termTokens t
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    omega

/-- The size of a formula is at most the number of its tokens. -/
theorem size_le_length_tokens (φ : Formula ℕ ℕ) : φ.size ≤ (tokens φ).length := by
  induction φ with
  | verum => simp [Formula.size, tokens]
  | atom a =>
    cases a with
    | eq s t =>
      have hs := one_le_termTokens s
      have ht := one_le_termTokens t
      simp only [Formula.size, Atom.size, tokens, atomTokens, List.length_cons,
        List.length_append]
      omega
    | ord o s t =>
      have hs := one_le_termTokens s
      have ht := one_le_termTokens t
      have ho : 2 ≤ (ordTokens o).length := by
        cases o <;> simp [ordTokens, numTokens]
      simp only [Formula.size, Atom.size, tokens, atomTokens, List.length_append]
      omega
    | rel P ts =>
      have hts := length_le_length_flatMap_termTokens ts
      simp only [Formula.size, Atom.size, tokens, atomTokens, List.length_cons,
        List.length_append, List.length_nil]
      omega
  | neg φ ih =>
    simp only [Formula.size, tokens, List.length_cons]
    omega
  | and φ ψ ihφ ihψ =>
    simp only [Formula.size, tokens, List.length_cons, List.length_append]
    omega
  | or φ ψ ihφ ihψ =>
    simp only [Formula.size, tokens, List.length_cons, List.length_append]
    omega
  | ex v φ ih =>
    simp only [Formula.size, tokens, List.length_cons]
    omega
  | all v φ ih =>
    simp only [Formula.size, tokens, List.length_cons]
    omega
  | exGe n v φ ih =>
    simp only [Formula.size, tokens, numTokens, List.length_cons, List.length_append,
      List.length_map, List.length_nil]
    omega

/-- A list of tokens is at most as long as the word of its bits. -/
theorem length_le_length_flatMap_bits (l : List Token) :
    l.length ≤ (l.flatMap Token.bits).length := by
  induction l with
  | nil => simp
  | cons t l ih =>
    have ht : t.bits.length = 5 := rfl
    simp only [List.flatMap_cons, List.length_append, List.length_cons, ht]
    omega

/-- The size of a formula is at most the length of its code. -/
theorem size_le_length_code (φ : Formula ℕ ℕ) : φ.size ≤ (code φ).length :=
  (size_le_length_tokens φ).trans (length_le_length_flatMap_bits (tokens φ))

end Lax238815Proofs.TokenReading
