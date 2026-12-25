import Lax238815.Numbering

/-!
# Unique readability of the codes of formulas

The tokens of a number are its binary digits, the least significant one first, each written
as a digit token (`digit`, `digits`), followed by the stop token (`numTokens_eq`, with the
tokens of one and two in `numTokens_one` and `numTokens_two`), which `isStopT` recognises and
tells apart from every digit token (`isStopT_digits`).

The code of a formula is a prefix code: the tokens of a number, of a term, of a list of terms
closed by the stop token, of an atom and of a formula can be read off the front of a list of
tokens in only one way. Tokens are blocks of five bits, and different tokens have different
blocks; a block of fewer than five bits writes no token (`tokenOf_short`). Hence the coding
of formulas by binary words is injective, and the code of a formula belongs to the decision
problem of a set of formulas exactly if the formula belongs to the set. Every term has at
least one token, so a list of terms has at most as many members as its code has tokens.
-/

namespace Lax238815Proofs.CodeFacts

open Lax434930.PolynomialTime Lax238815.Syntax Lax238815.SentenceCodes

/-- The token of a binary digit. -/
def digit (b : Bool) : Token := if b then Token.one else Token.zero

/-- The seventeen tokens, in the order of their numbers. -/
def allTokens : List Token :=
  [.verum, .neg, .and, .or, .ex, .all, .exGe, .x, .y, .const, .eq, .le, .succ, .rel, .zero,
    .one, .stop]

/-- The token written by a block of bits, if there is one. -/
def tokenOf (l : Word) : Option Token := allTokens.find? fun t => decide (t.bits = l)

/-- The token written by the five bits of a token is that token. -/
theorem tokenOf_bits (t : Token) : tokenOf t.bits = some t := by
  cases t <;> rfl

/-- A block of bits that writes a token consists of the five bits of that token. -/
theorem bits_of_tokenOf {l : Word} {t : Token} (h : tokenOf l = some t) : t.bits = l := by
  simpa using List.find?_some h

/-- Different tokens are written with different blocks of bits. -/
theorem bits_injective : Function.Injective Token.bits := fun a b h =>
  Option.some.inj (by rw [← tokenOf_bits a, ← tokenOf_bits b, h])

/-- Every token is written with five bits. -/
theorem bits_length (t : Token) : t.bits.length = 5 := rfl

/-- A block of fewer than five bits writes no token. -/
theorem tokenOf_short (w : Word) (h : w.length < 5) : tokenOf w = none := by
  unfold tokenOf
  rw [List.find?_eq_none]
  intro t _ ht
  have := bits_length t
  simp only [decide_eq_true_eq] at ht
  subst ht
  omega

/-- A list of tokens is determined by the word that writes its tokens one after another. -/
theorem flatMap_bits_injective : Function.Injective (List.flatMap Token.bits) := by
  intro l
  induction l with
  | nil =>
    intro l' h
    cases l' with
    | nil => rfl
    | cons t l' =>
      have := congrArg List.length h
      simp only [List.flatMap_nil, List.flatMap_cons, List.length_nil, List.length_append,
        bits_length] at this
      omega
  | cons t l ih =>
    intro l' h
    cases l' with
    | nil =>
      have := congrArg List.length h
      simp only [List.flatMap_nil, List.flatMap_cons, List.length_nil, List.length_append,
        bits_length] at this
      omega
    | cons t' l' =>
      rw [List.flatMap_cons, List.flatMap_cons] at h
      obtain ⟨h₁, h₂⟩ := List.append_inj h (by rw [bits_length, bits_length])
      rw [bits_injective h₁, ih h₂]

/-- The digits of a number: its tokens without the stop token at the end. -/
def digits (n : ℕ) : List Token := (Nat.bits n).map digit

/-- The tokens of a number are its digits and the stop token. -/
theorem numTokens_eq (n : ℕ) : numTokens n = digits n ++ [Token.stop] :=
  rfl

/-- The tokens of the number zero: the stop token alone. -/
theorem numTokens_zero : numTokens 0 = [Token.stop] := by
  simp [numTokens]

/-- The tokens of the number one are the digit one and the stop token. -/
theorem numTokens_one : numTokens 1 = [Token.one, Token.stop] := by
  simp [numTokens]

/-- The tokens of a number with a least significant digit: the digit, then the tokens of the
rest. -/
theorem numTokens_bit (b : Bool) (n : ℕ) (h : n = 0 → b = true) :
    numTokens (Nat.bit b n) = digit b :: numTokens n := by
  simp [numTokens, Nat.bits_append_bit n b h, digit]

/-- The tokens of the number `2` are the digits `0` and `1` and the stop token. -/
theorem numTokens_two : numTokens 2 = [Token.zero, Token.one, Token.stop] := by
  have h := numTokens_bit false 1 (fun h => absurd h (by norm_num))
  rw [show Nat.bit false 1 = 2 from rfl, numTokens_one] at h
  rw [h]
  rfl

/-- The two digits have different tokens. -/
theorem digit_injective : Function.Injective digit := by
  intro a b h
  cases a <;> cases b <;> simp [digit] at h ⊢

/-- The token of a digit is not the stop token. -/
theorem digit_ne_stop (b : Bool) : digit b ≠ Token.stop := by
  cases b <;> simp [digit]

/-- Whether a token is the stop token. -/
def isStopT : Token → Bool
  | .stop => true
  | _ => false

/-- No digit token of a number is the token `stop`. -/
theorem isStopT_digits (n : ℕ) : ∀ a ∈ digits n, isStopT a = false := by
  intro a ha
  obtain ⟨b, _, rfl⟩ := List.mem_map.1 ha
  cases b <;> rfl

/-- Unique readability of numbers: the tokens of a number at the front of a list of tokens
determine the number and the rest of the list. -/
theorem numTokens_append_inj {n m : ℕ} {r r' : List Token}
    (h : numTokens n ++ r = numTokens m ++ r') : n = m ∧ r = r' := by
  induction n using Nat.binaryRec' generalizing m with
  | zero =>
    induction m using Nat.binaryRec' with
    | zero => simpa [numTokens_zero] using h
    | bit c m hm _ =>
      rw [numTokens_zero, numTokens_bit c m hm] at h
      simp only [List.cons_append, List.cons.injEq] at h
      exact absurd h.1.symm (digit_ne_stop c)
  | bit b n hn ih =>
    induction m using Nat.binaryRec' with
    | zero =>
      rw [numTokens_zero, numTokens_bit b n hn] at h
      simp only [List.cons_append, List.cons.injEq] at h
      exact absurd h.1 (digit_ne_stop b)
    | bit c m hm _ =>
      rw [numTokens_bit b n hn, numTokens_bit c m hm] at h
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, rfl⟩ := ih h.2
      rw [digit_injective h.1]
      exact ⟨rfl, rfl⟩

/-- Unique readability of terms. -/
theorem termTokens_append_inj {s t : Term ℕ} {r r' : List Token}
    (h : termTokens s ++ r = termTokens t ++ r') : s = t ∧ r = r' := by
  cases s with
  | var v =>
    cases t with
    | var w => cases v <;> cases w <;> simp_all [termTokens, varToken]
    | const c => cases v <;> simp [termTokens, varToken] at h
  | const c =>
    cases t with
    | var w => cases w <;> simp [termTokens, varToken] at h
    | const d =>
      simp only [termTokens, List.cons_append, List.cons.injEq, true_and] at h
      obtain ⟨rfl, rfl⟩ := numTokens_append_inj h
      exact ⟨rfl, rfl⟩

/-- The tokens of a term do not begin with the stop token. -/
theorem termTokens_append_ne_stop (t : Term ℕ) (r r' : List Token) :
    termTokens t ++ r ≠ Token.stop :: r' := by
  cases t with
  | var v => cases v <;> simp [termTokens, varToken]
  | const c => simp [termTokens]

/-- Unique readability of lists of terms closed by the stop token. -/
theorem termsTokens_append_inj {ts ts' : List (Term ℕ)} {r r' : List Token}
    (h : ts.flatMap termTokens ++ Token.stop :: r = ts'.flatMap termTokens ++ Token.stop :: r') :
    ts = ts' ∧ r = r' := by
  induction ts generalizing ts' with
  | nil =>
    cases ts' with
    | nil => simpa using h
    | cons t ts' =>
      rw [List.flatMap_cons, List.append_assoc] at h
      exact absurd h.symm (termTokens_append_ne_stop t _ _)
  | cons s ts ih =>
    cases ts' with
    | nil =>
      rw [List.flatMap_cons, List.append_assoc] at h
      exact absurd h (termTokens_append_ne_stop s _ _)
    | cons t ts' =>
      rw [List.flatMap_cons, List.flatMap_cons, List.append_assoc, List.append_assoc] at h
      obtain ⟨rfl, h₁⟩ := termTokens_append_inj h
      obtain ⟨rfl, rfl⟩ := ih h₁
      exact ⟨rfl, rfl⟩

/-- A list of terms has at most as many members as its code has tokens. -/
theorem length_le_flatMap_termTokens (ts : List (Term ℕ)) :
    ts.length ≤ (ts.flatMap termTokens).length := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    have : 1 ≤ (termTokens t).length := by
      cases t <;> simp [termTokens]
    simp only [List.flatMap_cons, List.length_cons, List.length_append]
    omega

/-- Unique readability of atoms. -/
theorem atomTokens_append_inj {a b : Atom ℕ ℕ} {r r' : List Token}
    (h : atomTokens a ++ r = atomTokens b ++ r') : a = b ∧ r = r' := by
  rcases a with ⟨s, t⟩ | ⟨o | i, s, t⟩ | ⟨P, ts⟩ <;>
    rcases b with ⟨s', t'⟩ | ⟨o' | i', s', t'⟩ | ⟨P', ts'⟩ <;>
    simp only [atomTokens, ordTokens, List.cons_append, List.append_assoc, List.cons.injEq,
      reduceCtorEq, false_and, true_and] at h
  · obtain ⟨rfl, h₁⟩ := termTokens_append_inj h
    obtain ⟨rfl, rfl⟩ := termTokens_append_inj h₁
    exact ⟨rfl, rfl⟩
  · obtain ⟨rfl, h₁⟩ := numTokens_append_inj h
    obtain ⟨rfl, h₂⟩ := termTokens_append_inj h₁
    obtain ⟨rfl, rfl⟩ := termTokens_append_inj h₂
    exact ⟨rfl, rfl⟩
  · obtain ⟨rfl, h₁⟩ := numTokens_append_inj h
    obtain ⟨rfl, h₂⟩ := termTokens_append_inj h₁
    obtain ⟨rfl, rfl⟩ := termTokens_append_inj h₂
    exact ⟨rfl, rfl⟩
  · obtain ⟨rfl, h₁⟩ := numTokens_append_inj h
    rw [List.nil_append, List.nil_append] at h₁
    obtain ⟨rfl, rfl⟩ := termsTokens_append_inj h₁
    exact ⟨rfl, rfl⟩

/-- The tokens of an atom begin with the token of equality, of a distinguished symbol or of
a predicate. -/
theorem atomTokens_head (a : Atom ℕ ℕ) :
    ∃ t l, atomTokens a = t :: l ∧
      (t = Token.eq ∨ t = Token.le ∨ t = Token.succ ∨ t = Token.rel) := by
  rcases a with ⟨s, t⟩ | ⟨o | i, s, t⟩ | ⟨P, ts⟩ <;> simp [atomTokens, ordTokens]

/-- Unique readability of formulas: the tokens of a formula at the front of a list of tokens
determine the formula and the rest of the list. -/
theorem tokens_append_inj {φ ψ : Formula ℕ ℕ} {r r' : List Token}
    (h : tokens φ ++ r = tokens ψ ++ r') : φ = ψ ∧ r = r' := by
  induction φ generalizing ψ r r' with
  | verum =>
    cases ψ with
    | verum => simpa [tokens] using h
    | atom b =>
      obtain ⟨t, l, e, ht⟩ := atomTokens_head b
      simp only [tokens, e, List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, _⟩ := h
      simp at ht
    | _ => simp [tokens] at h
  | atom a =>
    cases ψ with
    | atom b =>
      obtain ⟨rfl, rfl⟩ := atomTokens_append_inj (by simpa only [tokens] using h)
      exact ⟨rfl, rfl⟩
    | _ =>
      obtain ⟨t, l, e, ht⟩ := atomTokens_head a
      simp only [tokens, e, List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, _⟩ := h
      simp at ht
  | neg φ ih =>
    cases ψ with
    | neg ψ =>
      simp only [tokens, List.cons_append, List.cons.injEq, true_and] at h
      obtain ⟨rfl, rfl⟩ := ih h
      exact ⟨rfl, rfl⟩
    | atom b =>
      obtain ⟨t, l, e, ht⟩ := atomTokens_head b
      simp only [tokens, e, List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, _⟩ := h
      simp at ht
    | _ => simp [tokens] at h
  | and φ₁ φ₂ ih₁ ih₂ =>
    cases ψ with
    | and ψ₁ ψ₂ =>
      simp only [tokens, List.cons_append, List.append_assoc, List.cons.injEq, true_and] at h
      obtain ⟨rfl, h₁⟩ := ih₁ h
      obtain ⟨rfl, rfl⟩ := ih₂ h₁
      exact ⟨rfl, rfl⟩
    | atom b =>
      obtain ⟨t, l, e, ht⟩ := atomTokens_head b
      simp only [tokens, e, List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, _⟩ := h
      simp at ht
    | _ => simp [tokens] at h
  | or φ₁ φ₂ ih₁ ih₂ =>
    cases ψ with
    | or ψ₁ ψ₂ =>
      simp only [tokens, List.cons_append, List.append_assoc, List.cons.injEq, true_and] at h
      obtain ⟨rfl, h₁⟩ := ih₁ h
      obtain ⟨rfl, rfl⟩ := ih₂ h₁
      exact ⟨rfl, rfl⟩
    | atom b =>
      obtain ⟨t, l, e, ht⟩ := atomTokens_head b
      simp only [tokens, e, List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, _⟩ := h
      simp at ht
    | _ => simp [tokens] at h
  | ex v φ ih =>
    cases ψ with
    | ex w ψ =>
      simp only [tokens, List.cons_append, List.cons.injEq, true_and] at h
      obtain ⟨hv, h⟩ := h
      obtain ⟨rfl, rfl⟩ := ih h
      cases v <;> cases w <;> simp_all [varToken]
    | atom b =>
      obtain ⟨t, l, e, ht⟩ := atomTokens_head b
      simp only [tokens, e, List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, _⟩ := h
      simp at ht
    | _ => simp [tokens] at h
  | all v φ ih =>
    cases ψ with
    | all w ψ =>
      simp only [tokens, List.cons_append, List.cons.injEq, true_and] at h
      obtain ⟨hv, h⟩ := h
      obtain ⟨rfl, rfl⟩ := ih h
      cases v <;> cases w <;> simp_all [varToken]
    | atom b =>
      obtain ⟨t, l, e, ht⟩ := atomTokens_head b
      simp only [tokens, e, List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, _⟩ := h
      simp at ht
    | _ => simp [tokens] at h
  | exGe n v φ ih =>
    cases ψ with
    | exGe m w ψ =>
      simp only [tokens, List.cons_append, List.append_assoc, List.cons.injEq, true_and] at h
      obtain ⟨rfl, h₁⟩ := numTokens_append_inj h
      simp only [List.cons.injEq] at h₁
      obtain ⟨hv, h₂⟩ := h₁
      obtain ⟨rfl, rfl⟩ := ih h₂
      cases v <;> cases w <;> simp_all [varToken]
    | atom b =>
      obtain ⟨t, l, e, ht⟩ := atomTokens_head b
      simp only [tokens, e, List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, _⟩ := h
      simp at ht
    | _ => simp [tokens] at h

/-- A formula is determined by its tokens. -/
theorem tokens_injective : Function.Injective tokens := fun φ ψ h =>
  (tokens_append_inj (r := []) (r' := []) (by rw [h])).1

/-- The coding of formulas by binary words is injective. -/
theorem code_injective : Function.Injective code := fun _ _ h =>
  tokens_injective (flatMap_bits_injective h)

/-- The code of a formula belongs to the decision problem of a set of formulas exactly if
the formula belongs to the set. -/
theorem mem_problem_code {S : Set (Formula ℕ ℕ)} {φ : Formula ℕ ℕ} :
    code φ ∈ problem S ↔ φ ∈ S :=
  ⟨fun ⟨_, hψ, h⟩ => code_injective h ▸ hψ, fun h => ⟨φ, h, rfl⟩⟩

/-- A word belongs to the decision problem of a set of formulas exactly if it is the code of
a member of the set. -/
theorem mem_problem_iff {S : Set (Formula ℕ ℕ)} {w : Word} :
    w ∈ problem S ↔ ∃ φ, w = code φ ∧ φ ∈ S :=
  ⟨fun ⟨φ, hφ, h⟩ => ⟨φ, h.symm, hφ⟩, fun ⟨φ, h, hφ⟩ => ⟨φ, hφ, h.symm⟩⟩

end Lax238815Proofs.CodeFacts
