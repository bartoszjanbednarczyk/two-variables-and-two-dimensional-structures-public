import Mathlib.Tactic.Positivity
import Lax238815.SwapFormulas
import Lax238815Proofs.CodeFacts

/-!
# The replacement of the distinguished symbols, on tokens

For constants `c, d`, the formula `replace c d φ` arises from `φ` by replacing every atom
`s ⪯₁ t` by `θ_⪯(s, t)` and every atom `S₁(s, t)` by `θ_S(s, t)`. This module computes the tokens of
`replace c d φ` from those of `φ` by a pass from left to right with a finite control and four
lists of tokens, and bounds the constants of a formula by the length of its code, so that
`2 ^ k - 1` and `2 ^ k`, for the length `k` of the code, are fresh. The facts:

* `patLe`, `patS`, `tokens_thetaLe`, `tokens_thetaS`: the tokens of `θ_⪯(s, t)` and of
  `θ_S(s, t)` follow fixed patterns with places for the tokens of `c`, `d`, `s` and `t`;
* `swCtl`, `swUpd`, `swStep`, `swRun`: the pass, whose state `SwState` is a phase and four
  lists; `swEmit` is what it writes after an atom with a distinguished symbol;
* `swRun_tokens`, `swap_tokens`: on the tokens of a formula, the pass writes the tokens of its
  replacement;
* `const_lt`, `numTokens_ones`, `numTokens_pow`, `tokC`, `tokD`, `tokC_eq`, `tokD_eq`,
  `fresh_two_pow`:
  every constant `m` of `φ` satisfies `m + 1 < 2 ^ k` for the length `k` of the code of `φ`,
  the tokens of the constants `2 ^ k - 1` and `2 ^ k` are written from a word of length `k`,
  and these two constants are distinct and do not occur in `φ`.
-/

namespace Lax238815Proofs.ReplacePass

open Lax434930.PolynomialTime
open Lax238815.Syntax Lax238815.SentenceCodes Lax238815.SwapFormulas
open Lax238815Proofs.CodeFacts

attribute [local instance] tokenDecEq

/-! ### The patterns of `θ_⪯` and `θ_S` -/

/-- A piece of a pattern: a token, or one of four places for lists of tokens. -/
abbrev Piece := Token ⊕ Fin 4

/-- The tokens written by a pattern when the lists `C`, `D`, `S`, `T` are put in its places
`0`, `1`, `2`, `3`. -/
def fill (C D S T : List Token) : List Piece → List Token
  | [] => []
  | .inl t :: r => t :: fill C D S T r
  | .inr i :: r =>
    (if i = 0 then C else if i = 1 then D else if i = 2 then S else T) ++ fill C D S T r

/-- The pattern of `θ_⪯(s, t)`: the places stand for the tokens of the constants `c`, `d` and
of the terms `s`, `t`. -/
def patLe : List Piece :=
  [.inl .or, .inl .and, .inl .le, .inl .one, .inl .stop, .inr 2, .inr 3,
    .inl .neg, .inl .and, .inl .eq, .inr 2, .inr 0, .inl .eq, .inr 3, .inr 1,
    .inl .and, .inl .eq, .inr 2, .inr 1, .inl .eq, .inr 3, .inr 0]

/-- The pattern of `θ_S(s, t)`. -/
def patS : List Piece :=
  [.inl .or, .inl .or, .inl .or,
    .inl .and, .inl .succ, .inl .one, .inl .stop, .inr 2, .inr 3,
    .inl .and, .inl .and, .inl .neg, .inl .eq, .inr 2, .inr 0, .inl .neg, .inl .eq, .inr 2, .inr 1,
    .inl .and, .inl .neg, .inl .eq, .inr 3, .inr 0, .inl .neg, .inl .eq, .inr 3, .inr 1,
    .inl .and, .inl .succ, .inl .one, .inl .stop, .inr 2, .inr 0, .inl .eq, .inr 3, .inr 1,
    .inl .and, .inl .eq, .inr 2, .inr 1, .inl .eq, .inr 3, .inr 0,
    .inl .and, .inl .eq, .inr 2, .inr 0, .inl .succ, .inl .one, .inl .stop, .inr 1, .inr 3]

/-- The tokens of `θ_⪯(s, t)` follow its pattern. -/
theorem tokens_thetaLe (c d : ℕ) (s t : Term ℕ) :
    tokens (thetaLe c d s t) = fill (termTokens (.const c)) (termTokens (.const d))
      (termTokens s) (termTokens t) patLe := by
  simp [fill, patLe, thetaLe, tokens, atomTokens, ordTokens, Formula.le,
    Formula.eq, numTokens_one]

/-- The tokens of `θ_S(s, t)` follow its pattern. -/
theorem tokens_thetaS (c d : ℕ) (s t : Term ℕ) :
    tokens (thetaS c d s t) = fill (termTokens (.const c)) (termTokens (.const d))
      (termTokens s) (termTokens t) patS := by
  simp [fill, patS, thetaS, notIn, tokens, atomTokens, ordTokens, Formula.succ,
    Formula.eq, numTokens_one]

/-! ### The pass over tokens -/

/-- What is written for an atom with a distinguished symbol: `N` holds the tokens of the
symbol, `S` and `T` those of the two terms, and `C` and `D` are put in the places `0` and `1`
of the patterns (those of the constants `c` and `d`). For `⪯₁` and `S₁` the patterns of `θ_⪯`
and `θ_S` are written, for the other symbols the atom itself. -/
def swEmit (C D N S T : List Token) : List Token :=
  if N = [Token.le, Token.one, Token.stop] then fill C D S T patLe
  else if N = [Token.succ, Token.one, Token.stop] then fill C D S T patS
  else N ++ (S ++ T)

/-- The lists kept by the pass: the tokens of the distinguished symbol and of the two terms
of the atom that is being read, and the tokens written so far. -/
abbrev Bufs := List Token × List Token × List Token × List Token

/-- The state of the pass: a phase and the four lists. The phases: `0` outside atoms with a
distinguished symbol, `1` in the index of the symbol, `2` before the first term, `3` in the
number of its constant, `4` before the second term, `5` in the number of its constant. -/
abbrev SwState := Fin 6 × Bufs

/-- The control of the pass: the next phase, and what is done with the token read: `0` it is
written, `1`, `2`, `3` it is added to the first, second or third list, `4` it is added to
the third list and the atom read is written. -/
def swCtl (p : Fin 6) (t : Token) : Fin 6 × Fin 5 :=
  match p.val, t with
  | 0, .le => (1, 1)
  | 0, .succ => (1, 1)
  | 0, _ => (0, 0)
  | 1, .stop => (2, 1)
  | 1, _ => (1, 1)
  | 2, .const => (3, 2)
  | 2, _ => (4, 2)
  | 3, .stop => (4, 2)
  | 3, _ => (3, 2)
  | 4, .const => (5, 3)
  | 4, _ => (0, 4)
  | 5, .stop => (0, 4)
  | _, _ => (5, 3)

/-- The four lists after a token is read, for each of the five things done with it. -/
def swUpd (C D : List Token) (k : Fin 5) (b : Bufs) (t : Token) :
    Bufs :=
  if k = 0 then (b.1, b.2.1, b.2.2.1, b.2.2.2 ++ [t])
  else if k = 1 then (b.1 ++ [t], b.2.1, b.2.2.1, b.2.2.2)
  else if k = 2 then (b.1, b.2.1 ++ [t], b.2.2.1, b.2.2.2)
  else if k = 3 then (b.1, b.2.1, b.2.2.1 ++ [t], b.2.2.2)
  else ([], [], [], b.2.2.2 ++ swEmit C D b.1 b.2.1 (b.2.2.1 ++ [t]))

/-- One step of the pass. -/
def swStep (C D : List Token) (s : SwState) (t : Token) : SwState :=
  ((swCtl s.1 t).1, swUpd C D (swCtl s.1 t).2 s.2 t)

/-- The state of the pass after a list of tokens. -/
def swRun (C D : List Token) (s : SwState) (l : List Token) : SwState :=
  l.foldl (swStep C D) s

variable {C D : List Token}

/-- The pass over `u ++ v` is the pass over `u` followed by the pass over `v`. -/
theorem swRun_append (s : SwState) (u v : List Token) :
    swRun C D s (u ++ v) = swRun C D (swRun C D s u) v :=
  List.foldl_append

/-- The pass over `t :: v` is one step on `t` followed by the pass over `v`. -/
theorem swRun_cons (s : SwState) (t : Token) (v : List Token) :
    swRun C D s (t :: v) = swRun C D (swStep C D s t) v :=
  rfl

/-- Outside atoms with a distinguished symbol, tokens other than those of the distinguished
symbols are written as they are. -/
theorem swRun_plain (out l r : List Token)
    (hl : ∀ t ∈ l, t ≠ Token.le ∧ t ≠ Token.succ) :
    swRun C D (0, [], [], [], out) (l ++ r) =
      swRun C D (0, [], [], [], out ++ l) r := by
  induction l generalizing out with
  | nil => simp
  | cons t l ih =>
    have ht := hl t List.mem_cons_self
    have hstep : swStep C D (0, [], [], [], out) t = (0, [], [], [], out ++ [t]) := by
      cases t <;> first | rfl | exact absurd rfl ht.1 | exact absurd rfl ht.2
    rw [List.cons_append, swRun_cons, hstep,
      ih _ fun t' ht' => hl t' (List.mem_cons_of_mem _ ht')]
    simp

/-- In the index of a distinguished symbol, tokens other than the stop token are added to
the first list. -/
theorem swRun_phase1 (N S T out l : List Token) (hl : ∀ t ∈ l, t ≠ Token.stop) :
    swRun C D (1, N, S, T, out) l = (1, N ++ l, S, T, out) := by
  induction l generalizing N with
  | nil => simp [swRun]
  | cons t l ih =>
    have ht := hl t List.mem_cons_self
    have hstep : swStep C D (1, N, S, T, out) t = (1, N ++ [t], S, T, out) := by
      cases t <;> first | rfl | exact absurd rfl ht
    rw [swRun_cons, hstep, ih _ fun t' ht' => hl t' (List.mem_cons_of_mem _ ht')]
    simp

/-- In the number of the constant of the first term, tokens other than the stop token are
added to the second list. -/
theorem swRun_phase3 (N S T out l : List Token) (hl : ∀ t ∈ l, t ≠ Token.stop) :
    swRun C D (3, N, S, T, out) l = (3, N, S ++ l, T, out) := by
  induction l generalizing S with
  | nil => simp [swRun]
  | cons t l ih =>
    have ht := hl t List.mem_cons_self
    have hstep : swStep C D (3, N, S, T, out) t = (3, N, S ++ [t], T, out) := by
      cases t <;> first | rfl | exact absurd rfl ht
    rw [swRun_cons, hstep, ih _ fun t' ht' => hl t' (List.mem_cons_of_mem _ ht')]
    simp

/-- In the number of the constant of the second term, tokens other than the stop token are
added to the third list. -/
theorem swRun_phase5 (N S T out l : List Token) (hl : ∀ t ∈ l, t ≠ Token.stop) :
    swRun C D (5, N, S, T, out) l = (5, N, S, T ++ l, out) := by
  induction l generalizing T with
  | nil => simp [swRun]
  | cons t l ih =>
    have ht := hl t List.mem_cons_self
    have hstep : swStep C D (5, N, S, T, out) t = (5, N, S, T ++ [t], out) := by
      cases t <;> first | rfl | exact absurd rfl ht
    rw [swRun_cons, hstep, ih _ fun t' ht' => hl t' (List.mem_cons_of_mem _ ht')]
    simp

/-- No digit is the stop token. -/
theorem digits_ne_stop (n : ℕ) : ∀ t ∈ digits n, t ≠ Token.stop := by
  intro t ht
  simp only [digits, List.mem_map] at ht
  obtain ⟨b, _, rfl⟩ := ht
  exact digit_ne_stop b

/-- The index of a distinguished symbol is added to the first list. -/
theorem swRun_index (N S T out r : List Token) (i : ℕ) :
    swRun C D (1, N, S, T, out) (numTokens i ++ r) =
      swRun C D (2, N ++ numTokens i, S, T, out) r := by
  rw [numTokens_eq, List.append_assoc, swRun_append,
    swRun_phase1 _ _ _ _ _ (digits_ne_stop i), List.singleton_append,
    swRun_cons, ← List.append_assoc]
  rfl

/-- The first term is added to the second list. -/
theorem swRun_first (N S T out r : List Token) (s : Term ℕ) :
    swRun C D (2, N, S, T, out) (termTokens s ++ r) =
      swRun C D (4, N, S ++ termTokens s, T, out) r := by
  cases s with
  | var v => cases v <;> rfl
  | const c =>
    have h : termTokens (.const c) = Token.const :: (digits c ++ [Token.stop]) := rfl
    have h₁ : swStep C D (2, N, S, T, out) Token.const =
        (3, N, S ++ [Token.const], T, out) := rfl
    have h₂ : swStep C D (3, N, S ++ [Token.const] ++ digits c, T, out)
        Token.stop = (4, N, S ++ [Token.const] ++ digits c ++ [Token.stop], T, out) :=
      rfl
    rw [h, List.cons_append, swRun_cons, h₁, List.append_assoc, swRun_append,
      swRun_phase3 _ _ _ _ _ (digits_ne_stop c), List.singleton_append,
      swRun_cons, h₂]
    simp

/-- After the second term the atom read is written. -/
theorem swRun_second (N S out r : List Token) (t : Term ℕ) :
    swRun C D (4, N, S, [], out) (termTokens t ++ r) =
      swRun C D (0, [], [], [], out ++ swEmit C D N S (termTokens t)) r := by
  cases t with
  | var v => cases v <;> rfl
  | const c =>
    have h : termTokens (.const c) = Token.const :: (digits c ++ [Token.stop]) := rfl
    have h₁ : swStep C D (4, N, S, [], out) Token.const =
        (5, N, S, [Token.const], out) := rfl
    have h₂ : swStep C D (5, N, S, [Token.const] ++ digits c, out)
        Token.stop = (0, [], [], [], out ++ swEmit C D N S
          ([Token.const] ++ digits c ++ [Token.stop])) := rfl
    rw [h, List.cons_append, swRun_cons, h₁, List.append_assoc, swRun_append,
      swRun_phase5 _ _ _ _ _ (digits_ne_stop c)]
    change swRun C D (swStep C D
      (5, N, S, [Token.const] ++ digits c, out) Token.stop) r = _
    rw [h₂]
    simp

/-- An atom with a distinguished symbol is read and then written. -/
theorem swRun_ord (out r : List Token) (o : OrdSym) (s t : Term ℕ) :
    swRun C D (0, [], [], [], out) (ordTokens o ++ (termTokens s ++ termTokens t) ++ r) =
      swRun C D (0, [], [], [],
        out ++ swEmit C D (ordTokens o) (termTokens s) (termTokens t)) r := by
  have key : ∀ (hd : Token) (i : ℕ), (hd = Token.le ∨ hd = Token.succ) →
      swRun C D (0, [], [], [], out)
        (hd :: numTokens i ++ (termTokens s ++ termTokens t) ++ r) =
      swRun C D (0, [], [], [],
        out ++ swEmit C D (hd :: numTokens i) (termTokens s) (termTokens t)) r := by
    intro hd i hhd
    have h₁ : swStep C D (0, [], [], [], out) hd = (1, [hd], [], [], out) := by
      rcases hhd with rfl | rfl <;> rfl
    rw [List.cons_append, List.cons_append, swRun_cons, h₁, List.append_assoc,
      List.append_assoc, swRun_index, swRun_first, List.nil_append,
      swRun_second]
    rfl
  cases o with
  | le i => exact key Token.le i (Or.inl rfl)
  | succ i => exact key Token.succ i (Or.inr rfl)

/-! ### The pass over the tokens of a formula -/

/-- The replacement leaves an atom with a distinguished symbol other than `⪯₁` and `S₁` as
it is. -/
theorem replace_ord_ne (c d : ℕ) (o : OrdSym) (s t : Term ℕ)
    (hle : o ≠ OrdSym.le 1) (hsucc : o ≠ OrdSym.succ 1) :
    replace c d (.atom (.ord o s t)) = (.atom (.ord o s t) : Formula ℕ ℕ) := by
  rw [replace]
  · intro s' t' h
    injection h with h
    exact hle h
  · intro s' t' h
    injection h with h
    exact hsucc h

/-- What the pass writes for an atom with a distinguished symbol are the tokens of its
replacement. -/
theorem swEmit_ord (c d : ℕ) (o : OrdSym) (s t : Term ℕ) :
    swEmit (termTokens (.const c)) (termTokens (.const d)) (ordTokens o) (termTokens s)
      (termTokens t) = tokens (replace c d (.atom (.ord o s t))) := by
  have hnum : ∀ i : ℕ, numTokens i = [Token.one, Token.stop] → i = 1 := fun i h =>
    (numTokens_append_inj (r := []) (r' := [])
      (by rw [h, numTokens_one])).1
  by_cases hle : o = OrdSym.le 1
  · subst hle
    have h : ordTokens (.le 1) = [Token.le, Token.one, Token.stop] := by
      simp [ordTokens, numTokens_one]
    rw [swEmit, if_pos h, ← tokens_thetaLe]
    rfl
  by_cases hsucc : o = OrdSym.succ 1
  · subst hsucc
    have h : ordTokens (.succ 1) = [Token.succ, Token.one, Token.stop] := by
      simp [ordTokens, numTokens_one]
    rw [swEmit, if_neg (by rw [h]; simp), if_pos h, ← tokens_thetaS]
    rfl
  have h₁ : ordTokens o ≠ [Token.le, Token.one, Token.stop] := by
    intro h
    cases o with
    | le i =>
      simp only [ordTokens, List.cons.injEq, true_and] at h
      exact hle (by rw [hnum i h])
    | succ i => simp [ordTokens] at h
  have h₂ : ordTokens o ≠ [Token.succ, Token.one, Token.stop] := by
    intro h
    cases o with
    | le i => simp [ordTokens] at h
    | succ i =>
      simp only [ordTokens, List.cons.injEq, true_and] at h
      exact hsucc (by rw [hnum i h])
  rw [swEmit, if_neg h₁, if_neg h₂, replace_ord_ne c d o s t hle hsucc]
  rfl

/-- The tokens of a number are not those of a distinguished symbol. -/
theorem plain_num (n : ℕ) : ∀ t ∈ numTokens n, t ≠ Token.le ∧ t ≠ Token.succ := by
  intro t ht
  simp only [numTokens, List.mem_append, List.mem_map, List.mem_singleton] at ht
  rcases ht with ⟨b, _, rfl⟩ | rfl
  · cases b <;> simp
  · simp

/-- The tokens of a term are not those of a distinguished symbol. -/
theorem plain_term (s : Term ℕ) :
    ∀ t ∈ termTokens s, t ≠ Token.le ∧ t ≠ Token.succ := by
  intro t ht
  cases s with
  | var v =>
    cases v <;> simp only [termTokens, varToken, List.mem_singleton] at ht <;> subst ht <;> simp
  | const c =>
    simp only [termTokens, List.mem_cons] at ht
    rcases ht with rfl | ht
    · simp
    · exact plain_num c t ht

/-- The tokens of a list of terms are not those of a distinguished symbol. -/
theorem plain_terms (ts : List (Term ℕ)) :
    ∀ t ∈ ts.flatMap termTokens, t ≠ Token.le ∧ t ≠ Token.succ := by
  intro t ht
  obtain ⟨s, _, hs⟩ := List.mem_flatMap.1 ht
  exact plain_term s t hs

/-- The pass over the tokens of a formula writes the tokens of its replacement. -/
theorem swRun_tokens (c d : ℕ) (φ : Formula ℕ ℕ) (out r : List Token) :
    swRun (termTokens (.const c)) (termTokens (.const d)) (0, [], [], [], out)
        (tokens φ ++ r) =
      swRun (termTokens (.const c)) (termTokens (.const d))
        (0, [], [], [], out ++ tokens (replace c d φ)) r := by
  induction φ generalizing out r with
  | verum => exact swRun_plain out [Token.verum] r (by simp)
  | atom a =>
    rcases a with ⟨s, t⟩ | ⟨o, s, t⟩ | ⟨P, ts⟩
    · refine swRun_plain out _ r fun t' ht' => ?_
      simp only [tokens, atomTokens, List.mem_cons, List.mem_append] at ht'
      rcases ht' with rfl | ht' | ht'
      · simp
      · exact plain_term s t' ht'
      · exact plain_term t t' ht'
    · rw [← swEmit_ord]
      exact swRun_ord out r o s t
    · refine swRun_plain out _ r fun t' ht' => ?_
      simp only [tokens, atomTokens, List.mem_cons, List.mem_append] at ht'
      rcases ht' with rfl | ht' | ht' | ht'
      · simp
      · exact plain_num P t' ht'
      · exact plain_terms ts t' ht'
      · have h : t' = Token.stop := by simpa using ht'
        subst h
        simp
  | neg φ ih =>
    have h := swRun_plain (C := termTokens (.const c)) (D := termTokens (.const d)) out
      [Token.neg] (tokens φ ++ r) (by simp)
    rw [show tokens (.neg φ) ++ r = [Token.neg] ++ (tokens φ ++ r) from rfl, h, ih]
    simp [replace, tokens]
  | and φ ψ ih₁ ih₂ =>
    have h := swRun_plain (C := termTokens (.const c)) (D := termTokens (.const d)) out
      [Token.and] (tokens φ ++ (tokens ψ ++ r)) (by simp)
    rw [show tokens (.and φ ψ) ++ r = [Token.and] ++ (tokens φ ++ (tokens ψ ++ r)) by
      simp [tokens], h, ih₁, ih₂]
    simp [replace, tokens]
  | or φ ψ ih₁ ih₂ =>
    have h := swRun_plain (C := termTokens (.const c)) (D := termTokens (.const d)) out
      [Token.or] (tokens φ ++ (tokens ψ ++ r)) (by simp)
    rw [show tokens (.or φ ψ) ++ r = [Token.or] ++ (tokens φ ++ (tokens ψ ++ r)) by
      simp [tokens], h, ih₁, ih₂]
    simp [replace, tokens]
  | ex v φ ih =>
    have h := swRun_plain (C := termTokens (.const c)) (D := termTokens (.const d)) out
      [Token.ex, varToken v] (tokens φ ++ r) (by cases v <;> simp [varToken])
    rw [show tokens (.ex v φ) ++ r = [Token.ex, varToken v] ++ (tokens φ ++ r) from rfl, h, ih]
    simp [replace, tokens]
  | all v φ ih =>
    have h := swRun_plain (C := termTokens (.const c)) (D := termTokens (.const d)) out
      [Token.all, varToken v] (tokens φ ++ r) (by cases v <;> simp [varToken])
    rw [show tokens (.all v φ) ++ r = [Token.all, varToken v] ++ (tokens φ ++ r) from rfl, h,
      ih]
    simp [replace, tokens]
  | exGe n v φ ih =>
    have h := swRun_plain (C := termTokens (.const c)) (D := termTokens (.const d)) out
      (Token.exGe :: (numTokens n ++ [varToken v])) (tokens φ ++ r) (by
        intro t' ht'
        simp only [List.mem_cons, List.mem_append] at ht'
        rcases ht' with rfl | ht' | ht'
        · simp
        · exact plain_num n t' ht'
        · have h : t' = varToken v := by simpa using ht'
          subst h
          cases v <;> simp [varToken])
    rw [show tokens (.exGe n v φ) ++ r =
      Token.exGe :: (numTokens n ++ [varToken v]) ++ (tokens φ ++ r) by simp [tokens], h, ih]
    simp [replace, tokens]

/-- The tokens that the pass writes for a list of tokens. -/
def swap (C D l : List Token) : List Token :=
  (swRun C D (0, [], [], [], []) l).2.2.2.2

/-- For the tokens of a formula the pass writes the tokens of its replacement. -/
theorem swap_tokens (c d : ℕ) (φ : Formula ℕ ℕ) :
    swap (termTokens (.const c)) (termTokens (.const d)) (tokens φ) =
      tokens (replace c d φ) := by
  have h := swRun_tokens c d φ [] []
  rw [List.append_nil] at h
  rw [swap, h]
  simp [swRun]

/-! ### Fresh constants -/

/-- The tokens of `2 ^ k - 1` are `k` digits one and the stop token. -/
theorem numTokens_ones (w : Word) :
    numTokens (2 ^ w.length - 1) = (w.map fun _ => Token.one) ++ [Token.stop] := by
  induction w with
  | nil => simp [numTokens_zero]
  | cons b w ih =>
    have h : 2 ^ (b :: w).length - 1 = Nat.bit true (2 ^ w.length - 1) := by
      have := Nat.one_le_two_pow (n := w.length)
      rw [Nat.bit_val, List.length_cons, pow_succ]
      simp only [Bool.toNat_true]
      omega
    rw [h, numTokens_bit true _ fun _ => rfl, ih]
    rfl

/-- The tokens of `2 ^ k` are `k` digits zero, the digit one and the stop token. -/
theorem numTokens_pow (w : Word) :
    numTokens (2 ^ w.length) = (w.map fun _ => Token.zero) ++ [Token.one, Token.stop] := by
  induction w with
  | nil => simp [numTokens_one]
  | cons b w ih =>
    have h : 2 ^ (b :: w).length = Nat.bit false (2 ^ w.length) := by
      rw [Nat.bit_val, List.length_cons, pow_succ]
      simp only [Bool.toNat_false]
      omega
    rw [h, numTokens_bit false _ fun h0 => absurd h0 (by positivity), ih]
    rfl

/-- An atom of a formula has at most as many tokens as the formula. -/
theorem atomTokens_length_le (φ : Formula ℕ ℕ) (a : Atom ℕ ℕ) (ha : a ∈ φ.atoms) :
    (atomTokens a).length ≤ (tokens φ).length := by
  induction φ with
  | verum => simp [Formula.atoms] at ha
  | atom b =>
    simp only [Formula.atoms, Set.mem_singleton_iff] at ha
    rw [ha]
    rfl
  | neg φ ih => exact (ih ha).trans (by simp [tokens])
  | and φ ψ ih₁ ih₂ =>
    rcases ha with ha | ha
    · exact (ih₁ ha).trans (by simp [tokens]; omega)
    · exact (ih₂ ha).trans (by simp [tokens]; omega)
  | or φ ψ ih₁ ih₂ =>
    rcases ha with ha | ha
    · exact (ih₁ ha).trans (by simp [tokens]; omega)
    · exact (ih₂ ha).trans (by simp [tokens]; omega)
  | ex v φ ih => exact (ih ha).trans (by simp [tokens]; omega)
  | all v φ ih => exact (ih ha).trans (by simp [tokens]; omega)
  | exGe n v φ ih => exact (ih ha).trans (by simp [tokens]; omega)

/-- A term of an atom has at most as many tokens as the atom. -/
theorem termTokens_length_le (a : Atom ℕ ℕ) (t : Term ℕ) (ht : t ∈ a.terms) :
    (termTokens t).length ≤ (atomTokens a).length := by
  rcases a with ⟨s, t'⟩ | ⟨o, s, t'⟩ | ⟨P, ts⟩
  · simp only [Atom.terms, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl <;> simp [atomTokens] <;> omega
  · simp only [Atom.terms, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl <;> simp [atomTokens] <;> omega
  · simp only [Atom.terms] at ht
    obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem ht
    simp [atomTokens]
    omega

/-- A constant of a formula is smaller than `2 ^ k - 1`, where `k` is the length of the
code of the formula. -/
theorem const_lt (φ : Formula ℕ ℕ) (m : ℕ) (hm : m ∈ φ.consts) :
    m + 1 < 2 ^ (code φ).length := by
  obtain ⟨a, ha, t, ht, hmt⟩ := hm
  have htm : t = Term.const m := by
    cases t with
    | var v => simp [Term.consts] at hmt
    | const c =>
      simp only [Term.consts, Set.mem_singleton_iff] at hmt
      rw [hmt]
  subst htm
  have h₁ := termTokens_length_le a _ ht
  have h₂ := atomTokens_length_le φ a ha
  have h₃ : (termTokens (.const m)).length = (Nat.bits m).length + 2 := by
    simp [termTokens, numTokens]
  have h₄ : (tokens φ).length ≤ (code φ).length := by
    have : ∀ l : List Token, l.length ≤ (l.flatMap Token.bits).length := by
      intro l
      induction l with
      | nil => simp
      | cons tk l ih =>
        simp only [List.flatMap_cons, List.length_cons, List.length_append, bits_length]
        omega
    exact this _
  have h₅ : m < 2 ^ (Nat.bits m).length := by
    rw [Nat.size_eq_bits_len]
    exact Nat.lt_size_self m
  have h₆ : 2 ^ ((Nat.bits m).length + 1) ≤ 2 ^ (code φ).length :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [pow_succ] at h₆
  omega

/-- The tokens of the constant `2 ^ k - 1`, for the length `k` of a word. -/
def tokC (w : Word) : List Token :=
  Token.const :: ((w.map fun _ => Token.one) ++ [Token.stop])

/-- The tokens of the constant `2 ^ k`, for the length `k` of a word. -/
def tokD (w : Word) : List Token :=
  Token.const :: ((w.map fun _ => Token.zero) ++ [Token.one, Token.stop])

/-- The tokens `tokC w` are those of the constant `2 ^ k - 1`, for the length `k` of `w`. -/
theorem tokC_eq (w : Word) : tokC w = termTokens (.const (2 ^ w.length - 1)) := by
  rw [tokC, termTokens, numTokens_ones]

/-- The tokens `tokD w` are those of the constant `2 ^ k`, for the length `k` of `w`. -/
theorem tokD_eq (w : Word) : tokD w = termTokens (.const (2 ^ w.length)) := by
  rw [tokD, termTokens, numTokens_pow]

/-- The constants `2 ^ k - 1` and `2 ^ k`, for the length `k` of the code of `φ`, are distinct
and do not occur in `φ`. -/
theorem fresh_two_pow (φ : Formula ℕ ℕ) :
    2 ^ (code φ).length - 1 ≠ 2 ^ (code φ).length ∧
      2 ^ (code φ).length - 1 ∉ φ.consts ∧ 2 ^ (code φ).length ∉ φ.consts := by
  have hpos := Nat.one_le_two_pow (n := (code φ).length)
  refine ⟨by omega, fun hc => ?_, fun hd => ?_⟩
  · have := const_lt φ _ hc
    omega
  · have := const_lt φ _ hd
    omega

end Lax238815Proofs.ReplacePass
