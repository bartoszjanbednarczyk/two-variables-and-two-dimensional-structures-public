import Lax238815.Syntax
import Lax238815.Semantics
import Lax238815.SentenceCodes
import Lax238815Proofs.CodeFacts
import Lax238815Proofs.PolyTimeIteration

/-!
# Renaming the distinguished symbols of a formula, on formulas and on codes

A map `r` on the distinguished symbols renames them in a formula (`ren`). Renaming keeps the
free variables, the absence of counting quantifiers and the shape of the atoms, and it maps the
set of distinguished symbols of a formula to its image under `r` (`freeVars_ren`,
`countingFree_ren`, `atoms_ren`, `ordSyms_ren`). A renamed formula holds in a structure exactly
if the formula holds in the structure that reads every symbol as its new name is read
(`sat_ren`), and a map that fixes the symbols of a formula does not change it (`ren_eq_self`).

On codes, the renaming that doubles the indices of the symbols of one or both kinds (`up`, which
`down`, halving the even nonzero indices, undoes: `down_up`) is computed in polynomial time by a
function on binary words (`widen`, `polyTime_widen`, `widen_bits`). On tokens, it inserts a digit
`0` after the token of every marked symbol (`ins`); on the tokens of a formula whose distinguished
symbols have nonzero indices, this gives the tokens of the formula renamed by `up` (`ins_tokens`).
Removing these digits again gives the tokens of the formula renamed by `down` (`strip`,
`strip_tokens`). A word that `widen` sends to a word written in tokens is itself written in tokens,
whose insertion gives the tokens of the image (`tokens_of_widen`, with `tokens_of_prefix` for words
that begin with given tokens).
-/

namespace Lax238815Proofs.OrdRenaming

open Lax434930.PolynomialTime
open Lax238815.Syntax Lax238815.Semantics
open Lax238815.PolynomialTime Lax238815.SentenceCodes
open Lax238815Proofs.CodeFacts
open Lax238815Proofs.PolyTimeIteration

/-! ### Renaming the distinguished symbols of a formula -/

/-- An atom with its distinguished symbol renamed by `r`. -/
def renAtom {ν κ : Type} (r : OrdSym → OrdSym) : Atom ν κ → Atom ν κ
  | .eq s t => .eq s t
  | .ord o s t => .ord (r o) s t
  | .rel P ts => .rel P ts

/-- A formula with its distinguished symbols renamed by `r`. -/
def ren {ν κ : Type} (r : OrdSym → OrdSym) : Formula ν κ → Formula ν κ
  | .verum => .verum
  | .atom a => .atom (renAtom r a)
  | .neg φ => .neg (ren r φ)
  | .and φ ψ => .and (ren r φ) (ren r ψ)
  | .or φ ψ => .or (ren r φ) (ren r ψ)
  | .ex v φ => .ex v (ren r φ)
  | .all v φ => .all v (ren r φ)
  | .exGe n v φ => .exGe n v (ren r φ)

/-- Renaming the distinguished symbols does not change the free variables. -/
theorem freeVars_ren {ν κ : Type} (r : OrdSym → OrdSym) (φ : Formula ν κ) :
    (ren r φ).freeVars = φ.freeVars := by
  induction φ with
  | atom a => cases a <;> rfl
  | verum => rfl
  | neg φ ih => simpa [ren, Formula.freeVars] using ih
  | and φ ψ ih₁ ih₂ => simp [ren, Formula.freeVars, ih₁, ih₂]
  | or φ ψ ih₁ ih₂ => simp [ren, Formula.freeVars, ih₁, ih₂]
  | ex v φ ih => simp [ren, Formula.freeVars, ih]
  | all v φ ih => simp [ren, Formula.freeVars, ih]
  | exGe n v φ ih => simp [ren, Formula.freeVars, ih]

/-- Renaming the distinguished symbols introduces no counting quantifiers. -/
theorem countingFree_ren {ν κ : Type} (r : OrdSym → OrdSym)
    (φ : Formula ν κ) : (ren r φ).CountingFree ↔ φ.CountingFree := by
  induction φ with
  | atom a => simp [ren, Formula.CountingFree]
  | verum => simp [ren, Formula.CountingFree]
  | neg φ ih => simpa [ren, Formula.CountingFree] using ih
  | and φ ψ ih₁ ih₂ => simp [ren, Formula.CountingFree, ih₁, ih₂]
  | or φ ψ ih₁ ih₂ => simp [ren, Formula.CountingFree, ih₁, ih₂]
  | ex v φ ih => simpa [ren, Formula.CountingFree] using ih
  | all v φ ih => simpa [ren, Formula.CountingFree] using ih
  | exGe n v φ _ => simp [ren, Formula.CountingFree]

/-- The atoms of a renamed formula are the renamed atoms of the formula. -/
theorem atoms_ren {ν κ : Type} (r : OrdSym → OrdSym) (φ : Formula ν κ) :
    (ren r φ).atoms = renAtom r '' φ.atoms := by
  induction φ with
  | atom a => simp [ren, Formula.atoms]
  | verum => simp [ren, Formula.atoms]
  | neg φ ih => simpa [ren, Formula.atoms] using ih
  | and φ ψ ih₁ ih₂ => simp [ren, Formula.atoms, ih₁, ih₂, Set.image_union]
  | or φ ψ ih₁ ih₂ => simp [ren, Formula.atoms, ih₁, ih₂, Set.image_union]
  | ex v φ ih => simpa [ren, Formula.atoms] using ih
  | all v φ ih => simpa [ren, Formula.atoms] using ih
  | exGe n v φ ih => simpa [ren, Formula.atoms] using ih

/-- The distinguished symbols of a renamed formula are the renamed distinguished symbols of
the formula. -/
theorem ordSyms_ren {ν κ : Type} (r : OrdSym → OrdSym) (φ : Formula ν κ) :
    (ren r φ).ordSyms = r '' φ.ordSyms := by
  ext o
  simp only [Formula.ordSyms, atoms_ren, Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨s, t, a, ha, he⟩
    cases a with
    | eq s' t' => simp [renAtom] at he
    | rel P ts => simp [renAtom] at he
    | ord o' s' t' =>
      simp only [renAtom, Atom.ord.injEq] at he
      exact ⟨o', ⟨s', t', ha⟩, he.1⟩
  · rintro ⟨o', ⟨s, t, ha⟩, rfl⟩
    exact ⟨s, t, _, ha, rfl⟩

/-- A renamed formula holds in a structure exactly if the formula holds in a structure with
the same domain, predicates and constants in which every distinguished symbol of the formula
is read as its new name is read in the first structure. -/
theorem sat_ren {ν κ A : Type} (𝔄 𝔅 : Struct ν κ A) (r : OrdSym → OrdSym)
    (hrel : 𝔅.rel = 𝔄.rel) (hconst : 𝔅.const = 𝔄.const) (φ : Formula ν κ)
    (h : ∀ o ∈ φ.ordSyms, 𝔅.ord (r o) = 𝔄.ord o) (g : Var → A) :
    𝔅.Sat g (ren r φ) ↔ 𝔄.Sat g φ := by
  have hval : ∀ g : Var → A, 𝔅.val g = 𝔄.val g := by
    intro g
    funext t
    cases t with
    | var v => rfl
    | const c => simp [Struct.val, hconst]
  induction φ generalizing g with
  | verum => simp [ren, Struct.Sat]
  | atom a =>
    cases a with
    | eq s t => simp [ren, renAtom, Struct.Sat, Struct.HoldsAtom, hval]
    | rel P ts => simp [ren, renAtom, Struct.Sat, Struct.HoldsAtom, hval, hrel]
    | ord o s t =>
      have ho : 𝔅.ord (r o) = 𝔄.ord o := h o ⟨s, t, by simp [Formula.atoms]⟩
      simp [ren, renAtom, Struct.Sat, Struct.HoldsAtom, hval, ho]
  | neg φ ih =>
    simp only [ren, Struct.Sat]
    exact not_congr (ih (fun o ho => h o ho) g)
  | and φ ψ ih₁ ih₂ =>
    simp only [ren, Struct.Sat]
    exact and_congr (ih₁ (fun o ⟨s, t, ho⟩ => h o ⟨s, t, Or.inl ho⟩) g)
      (ih₂ (fun o ⟨s, t, ho⟩ => h o ⟨s, t, Or.inr ho⟩) g)
  | or φ ψ ih₁ ih₂ =>
    simp only [ren, Struct.Sat]
    exact or_congr (ih₁ (fun o ⟨s, t, ho⟩ => h o ⟨s, t, Or.inl ho⟩) g)
      (ih₂ (fun o ⟨s, t, ho⟩ => h o ⟨s, t, Or.inr ho⟩) g)
  | ex v φ ih =>
    simp only [ren, Struct.Sat]
    exact exists_congr fun a => ih (fun o ho => h o ho) _
  | all v φ ih =>
    simp only [ren, Struct.Sat]
    exact forall_congr' fun a => ih (fun o ho => h o ho) _
  | exGe n v φ ih =>
    simp only [ren, Struct.Sat]
    exact exists_congr fun s => and_congr Iff.rfl
      (forall₂_congr fun a _ => ih (fun o ho => h o ho) _)

/-- Renaming the distinguished symbols by a map that fixes those of the formula does not
change the formula. -/
theorem ren_eq_self {ν κ : Type} (r : OrdSym → OrdSym) (φ : Formula ν κ)
    (h : ∀ o ∈ φ.ordSyms, r o = o) : ren r φ = φ := by
  induction φ with
  | verum => rfl
  | atom a =>
    cases a with
    | eq s t => rfl
    | rel P ts => rfl
    | ord o s t =>
      have ho : r o = o := h o ⟨s, t, by simp [Formula.atoms]⟩
      simp [ren, renAtom, ho]
  | neg φ ih => simp [ren, ih fun o ho => h o ho]
  | and φ ψ ih₁ ih₂ =>
    simp [ren, ih₁ fun o ⟨s, t, ho⟩ => h o ⟨s, t, Or.inl ho⟩,
      ih₂ fun o ⟨s, t, ho⟩ => h o ⟨s, t, Or.inr ho⟩]
  | or φ ψ ih₁ ih₂ =>
    simp [ren, ih₁ fun o ⟨s, t, ho⟩ => h o ⟨s, t, Or.inl ho⟩,
      ih₂ fun o ⟨s, t, ho⟩ => h o ⟨s, t, Or.inr ho⟩]
  | ex v φ ih => simp [ren, ih fun o ho => h o ho]
  | all v φ ih => simp [ren, ih fun o ho => h o ho]
  | exGe n v φ ih => simp [ren, ih fun o ho => h o ho]

/-! ### Doubling the index of a distinguished symbol, on tokens -/

/-- The tokens after which a digit `0` is inserted: the token of `⪯` if `bl` holds and the
token of `S` if `bs` holds. -/
def marked (bl bs : Bool) : Token → Bool
  | .le => bl
  | .succ => bs
  | _ => false

/-- A token, followed by the digit `0` if the token is marked. -/
def ins (bl bs : Bool) (t : Token) : List Token :=
  if marked bl bs t then [t, Token.zero] else [t]

/-- The test whether a token is the digit `0`. -/
def isZero : Token → Bool
  | .zero => true
  | _ => false

/-- Removing the digit `0` that follows a marked token; the Boolean says whether the token
just read was marked. -/
def strip (bl bs : Bool) : Bool → List Token → List Token
  | _, [] => []
  | p, t :: l =>
    if p && isZero t then strip bl bs false l else t :: strip bl bs (marked bl bs t) l

/-- The index `i`, doubled if `b` holds. -/
def dbl (b : Bool) (i : ℕ) : ℕ := if b then 2 * i else i

/-- The index `i`, halved if `b` holds and `i` is even and not zero. -/
def hlv (b : Bool) (i : ℕ) : ℕ :=
  if b = true ∧ i ≠ 0 ∧ i % 2 = 0 then i / 2 else i

/-- Doubling the indices of the orders if `bl` holds and of the successors if `bs` holds. -/
def up (bl bs : Bool) : OrdSym → OrdSym
  | .le i => .le (dbl bl i)
  | .succ i => .succ (dbl bs i)

/-- Halving the even indices of the orders if `bl` holds and of the successors if `bs`
holds. -/
def down (bl bs : Bool) : OrdSym → OrdSym
  | .le i => .le (hlv bl i)
  | .succ i => .succ (hlv bs i)

/-- Halving undoes doubling. -/
theorem down_up (bl bs : Bool) (o : OrdSym) :
    down bl bs (up bl bs o) = o := by
  have h : ∀ (b : Bool) (i : ℕ), hlv b (dbl b i) = i := by
    intro b i
    cases b with
    | false => simp [hlv, dbl]
    | true =>
      simp only [hlv, dbl, if_true, true_and]
      split <;> omega
  cases o <;> simp [down, up, h]

/-- Removing the inserted digits gives the tokens back. -/
theorem strip_ins (bl bs : Bool) (T : List Token) :
    strip bl bs false (T.flatMap (ins bl bs)) = T := by
  induction T with
  | nil => rfl
  | cons t T ih =>
    rw [List.flatMap_cons, ins]
    by_cases ht : marked bl bs t = true
    · simp [strip, ht, isZero, ih]
    · simp [strip, ht, ih]

/-- The tokens of a number: after a marked token, a leading digit `0` is removed, which
halves the number. -/
theorem strip_numTokens (bl bs p : Bool) (n : ℕ) (l : List Token) :
    strip bl bs p (numTokens n ++ l) = numTokens (hlv p n) ++ strip bl bs false l := by
  have hdigits : ∀ ds : List Bool,
      strip bl bs false (ds.map digit ++ (Token.stop :: l)) =
        ds.map digit ++ (Token.stop :: strip bl bs false l) := by
    intro ds
    induction ds with
    | nil => simp [strip, marked]
    | cons b ds ih => cases b <;> simp [strip, marked, ih, digit]
  have hfalse : ∀ m : ℕ, strip bl bs false (numTokens m ++ l) =
      numTokens m ++ strip bl bs false l := by
    intro m
    simp only [numTokens_eq, digits, List.append_assoc, List.singleton_append]
    exact hdigits _
  cases p with
  | false => simpa [hlv] using hfalse n
  | true =>
    induction n using Nat.binaryRec' with
    | zero => simp [numTokens_zero, strip, isZero, marked, hlv]
    | bit b m hm _ =>
      rw [numTokens_bit b m hm]
      cases b with
      | false =>
        have hm0 : m ≠ 0 := fun h => by simpa using hm h
        have hh : hlv true (Nat.bit false m) = m := by
          simp [hlv, Nat.bit_val, hm0]
        rw [hh]
        simpa [strip, isZero, digit] using hfalse m
      | true =>
        have hh : hlv true (Nat.bit true m) = Nat.bit true m := by
          simp [hlv, Nat.bit_val]
        rw [hh, numTokens_bit true m hm]
        simpa [strip, isZero, digit, marked] using hfalse m

/-- The tokens of a term contain no marked token. -/
theorem strip_termTokens (bl bs : Bool) (t : Term ℕ) (l : List Token) :
    strip bl bs false (termTokens t ++ l) = termTokens t ++ strip bl bs false l := by
  cases t with
  | var v => cases v <;> simp [termTokens, varToken, strip, marked]
  | const c =>
    simpa [termTokens, strip, marked, hlv] using strip_numTokens bl bs false c l

/-- The tokens of a list of terms contain no marked token. -/
theorem strip_termsTokens (bl bs : Bool) (ts : List (Term ℕ))
    (l : List Token) :
    strip bl bs false (ts.flatMap termTokens ++ l) =
      ts.flatMap termTokens ++ strip bl bs false l := by
  induction ts with
  | nil => rfl
  | cons t ts ih => rw [List.flatMap_cons, List.append_assoc, strip_termTokens, ih,
      List.append_assoc]

/-- Removing the inserted digits from the tokens of an atom halves the indices. -/
theorem strip_atomTokens (bl bs : Bool) (a : Atom ℕ ℕ) (l : List Token) :
    strip bl bs false (atomTokens a ++ l) =
      atomTokens (renAtom (down bl bs) a) ++ strip bl bs false l := by
  cases a with
  | eq s t =>
    simp only [atomTokens, renAtom, List.cons_append, List.append_assoc]
    rw [strip]
    simp only [Bool.false_and, Bool.false_eq_true, if_false, marked]
    rw [strip_termTokens, strip_termTokens]
  | rel P ts =>
    simp only [atomTokens, renAtom, List.cons_append, List.append_assoc]
    rw [strip]
    simp only [Bool.false_and, Bool.false_eq_true, if_false, marked]
    rw [strip_numTokens, strip_termsTokens]
    simp [hlv, strip, marked]
  | ord o s t =>
    cases o with
    | le i =>
      simp only [atomTokens, ordTokens, renAtom, down, List.cons_append, List.append_assoc]
      rw [strip]
      simp only [Bool.false_and, Bool.false_eq_true, if_false, marked]
      rw [strip_numTokens, strip_termTokens, strip_termTokens]
    | succ i =>
      simp only [atomTokens, ordTokens, renAtom, down, List.cons_append, List.append_assoc]
      rw [strip]
      simp only [Bool.false_and, Bool.false_eq_true, if_false, marked]
      rw [strip_numTokens, strip_termTokens, strip_termTokens]

/-- Removing the inserted digits from the tokens of a formula halves the indices of its
distinguished symbols. -/
theorem strip_tokens (bl bs : Bool) (χ : Formula ℕ ℕ) (l : List Token) :
    strip bl bs false (tokens χ ++ l) = tokens (ren (down bl bs) χ) ++ strip bl bs false l := by
  induction χ generalizing l with
  | verum => simp [tokens, ren, strip, marked]
  | atom a => simpa [tokens, ren] using strip_atomTokens bl bs a l
  | neg φ ih => simp [tokens, ren, strip, marked, ih]
  | and φ ψ ih₁ ih₂ => simp [tokens, ren, strip, marked, ih₁, ih₂]
  | or φ ψ ih₁ ih₂ => simp [tokens, ren, strip, marked, ih₁, ih₂]
  | ex v φ ih => cases v <;> simp [tokens, ren, varToken, strip, marked, ih]
  | all v φ ih => cases v <;> simp [tokens, ren, varToken, strip, marked, ih]
  | exGe n v φ ih =>
    simp only [tokens, ren, List.cons_append, List.append_assoc]
    rw [strip]
    simp only [Bool.false_and, Bool.false_eq_true, if_false, marked]
    rw [strip_numTokens]
    cases v <;> simp [varToken, strip, marked, hlv, ih]

/-- The index of a distinguished symbol. -/
def idx : OrdSym → ℕ
  | .le i => i
  | .succ i => i

/-- Tokens none of which is marked are not changed by the insertion. -/
theorem flatMap_ins_of_unmarked (bl bs : Bool) (T : List Token)
    (h : ∀ t ∈ T, marked bl bs t = false) : T.flatMap (ins bl bs) = T := by
  induction T with
  | nil => rfl
  | cons t T ih =>
    rw [List.flatMap_cons, ih fun t' ht' => h t' (List.mem_cons_of_mem _ ht'), ins,
      h t List.mem_cons_self]
    rfl

/-- The tokens of a number are not changed by the insertion. -/
theorem ins_numTokens (bl bs : Bool) (n : ℕ) :
    (numTokens n).flatMap (ins bl bs) = numTokens n := by
  refine flatMap_ins_of_unmarked bl bs _ fun t ht => ?_
  simp only [numTokens, List.mem_append, List.mem_map, List.mem_singleton] at ht
  rcases ht with ⟨b, -, rfl⟩ | rfl
  · cases b <;> rfl
  · rfl

/-- The tokens of a term are not changed by the insertion. -/
theorem ins_termTokens (bl bs : Bool) (t : Term ℕ) :
    (termTokens t).flatMap (ins bl bs) = termTokens t := by
  cases t with
  | var v => cases v <;> rfl
  | const c =>
    rw [termTokens, List.flatMap_cons, ins_numTokens]
    rfl

/-- The tokens of a list of terms are not changed by the insertion. -/
theorem ins_termsTokens (bl bs : Bool) (ts : List (Term ℕ)) :
    (ts.flatMap termTokens).flatMap (ins bl bs) = ts.flatMap termTokens := by
  induction ts with
  | nil => rfl
  | cons t ts ih => rw [List.flatMap_cons, List.flatMap_append, ins_termTokens, ih]

/-- The tokens of `dbl b i` for `i ≠ 0`: the digit `0` if `b` holds, then the tokens of `i`. -/
theorem numTokens_dbl (b : Bool) (i : ℕ) (hi : i ≠ 0) :
    numTokens (dbl b i) = (if b then [Token.zero] else []) ++ numTokens i := by
  cases b with
  | false => simp [dbl]
  | true =>
    have h := numTokens_bit false i (fun h => absurd h hi)
    rw [Nat.bit_false_apply] at h
    simpa [dbl, digit] using h

/-- The insertion on the tokens of an atom doubles the index of its distinguished symbol, if
the index is not zero. -/
theorem ins_atomTokens (bl bs : Bool) (a : Atom ℕ ℕ)
    (h : ∀ o s t, a = Atom.ord o s t → idx o ≠ 0) :
    (atomTokens a).flatMap (ins bl bs) = atomTokens (renAtom (up bl bs) a) := by
  cases a with
  | eq s t =>
    simp only [atomTokens, renAtom, List.flatMap_cons, List.flatMap_append, ins_termTokens]
    rfl
  | rel P ts =>
    simp only [atomTokens, renAtom, List.flatMap_cons, List.flatMap_append, ins_numTokens,
      ins_termsTokens]
    rfl
  | ord o s t =>
    have ho := h o s t rfl
    cases o with
    | le i =>
      simp only [atomTokens, ordTokens, renAtom, up, List.flatMap_cons, List.flatMap_append,
        ins_numTokens, ins_termTokens, numTokens_dbl bl i ho]
      cases bl <;> rfl
    | succ i =>
      simp only [atomTokens, ordTokens, renAtom, up, List.flatMap_cons, List.flatMap_append,
        ins_numTokens, ins_termTokens, numTokens_dbl bs i ho]
      cases bs <;> rfl

/-- The insertion on the tokens of a formula doubles the indices of its distinguished
symbols, if none of these indices is zero. -/
theorem ins_tokens (bl bs : Bool) (φ : Formula ℕ ℕ)
    (h : ∀ o ∈ φ.ordSyms, idx o ≠ 0) :
    (tokens φ).flatMap (ins bl bs) = tokens (ren (up bl bs) φ) := by
  induction φ with
  | verum => rfl
  | atom a =>
    exact ins_atomTokens bl bs a fun o s t ha => h o ⟨s, t, by simp [Formula.atoms, ha]⟩
  | neg φ ih =>
    simp only [tokens, ren, List.flatMap_cons, ih fun o ho => h o ho]
    rfl
  | and φ ψ ih₁ ih₂ =>
    simp only [tokens, ren, List.flatMap_cons, List.flatMap_append,
      ih₁ fun o ⟨s, t, ho⟩ => h o ⟨s, t, Or.inl ho⟩,
      ih₂ fun o ⟨s, t, ho⟩ => h o ⟨s, t, Or.inr ho⟩]
    rfl
  | or φ ψ ih₁ ih₂ =>
    simp only [tokens, ren, List.flatMap_cons, List.flatMap_append,
      ih₁ fun o ⟨s, t, ho⟩ => h o ⟨s, t, Or.inl ho⟩,
      ih₂ fun o ⟨s, t, ho⟩ => h o ⟨s, t, Or.inr ho⟩]
    rfl
  | ex v φ ih =>
    simp only [tokens, ren, List.flatMap_cons, ih fun o ho => h o ho]
    cases v <;> rfl
  | all v φ ih =>
    simp only [tokens, ren, List.flatMap_cons, ih fun o ho => h o ho]
    cases v <;> rfl
  | exGe n v φ ih =>
    simp only [tokens, ren, List.flatMap_cons, List.flatMap_append, ins_numTokens,
      ih fun o ho => h o ho]
    cases v <;> rfl

/-! ### The insertion on binary words -/

/-- The word written for a block of bits: the block of a marked token is followed by the
block of the digit `0`; every other block is kept. -/
def block (bl bs : Bool) (u : Word) : Word :=
  match tokenOf u with
  | some t => (ins bl bs t).flatMap Token.bits
  | none => u

/-- The insertion on binary words, block by block. -/
def widen (bl bs : Bool) (w : Word) : Word :=
  (blocksOfWidth 5 w).flatMap (block bl bs)

/-- The insertion on binary words is computable in polynomial time. -/
theorem polyTime_widen (bl bs : Bool) : PolyTime (widen bl bs) :=
  polyTime_flatMap_blocksOfWidth 5 (block bl bs)

/-- On a word that writes tokens, the insertion on binary words is the insertion on
tokens. -/
theorem widen_bits (bl bs : Bool) (T : List Token) :
    widen bl bs (T.flatMap Token.bits) = (T.flatMap (ins bl bs)).flatMap Token.bits := by
  have hblocks : blocksOfWidth 5 (T.flatMap Token.bits) = T.map Token.bits := by
    rw [List.flatMap_def]
    exact blocksOfWidth_flatten (by decide) _ fun u hu => by
      obtain ⟨t, -, rfl⟩ := List.mem_map.1 hu
      rfl
  rw [widen, hblocks, List.flatMap_map, List.flatMap_assoc]
  refine List.flatMap_congr fun t _ => ?_
  rw [block, tokenOf_bits]

/-- If a word that begins with the blocks of some tokens writes a list of tokens, then the
list begins with these tokens, and the rest of the word writes the rest of the list. -/
theorem tokens_of_prefix (P T : List Token) (R : Word)
    (h : P.flatMap Token.bits ++ R = T.flatMap Token.bits) :
    ∃ T', T = P ++ T' ∧ R = T'.flatMap Token.bits := by
  induction P generalizing T with
  | nil => exact ⟨T, rfl, by simpa using h⟩
  | cons p P ih =>
    cases T with
    | nil =>
      have := congrArg List.length h
      simp [bits_length] at this
    | cons t T =>
      rw [List.flatMap_cons, List.flatMap_cons, List.append_assoc] at h
      obtain ⟨h₁, h₂⟩ := List.append_inj h (by rw [bits_length, bits_length])
      obtain ⟨T', rfl, hR⟩ := ih T h₂
      exact ⟨T', by rw [bits_injective h₁]; rfl, hR⟩

/-- If the insertion on binary words gives a word that writes tokens, then the given word
writes tokens, and the insertion on these tokens gives those tokens. -/
theorem tokens_of_widen (bl bs : Bool) (w : Word) :
    ∀ T : List Token, widen bl bs w = T.flatMap Token.bits →
      ∃ T₀ : List Token, w = T₀.flatMap Token.bits ∧ T₀.flatMap (ins bl bs) = T := by
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | _ n ih =>
    intro T h
    by_cases hw : w = []
    · subst hw
      have hT : T = [] := flatMap_bits_injective (by simpa [widen] using h.symm)
      exact ⟨[], rfl, hT.symm⟩
    · have hlen : (w.drop 5).length < n := by
        have : w.length ≠ 0 := fun h0 => hw (List.eq_nil_of_length_eq_zero h0)
        rw [List.length_drop]
        omega
      rw [widen, blocksOfWidth, dif_neg (by simp [hw]), List.flatMap_cons] at h
      change block bl bs (w.take 5) ++ widen bl bs (w.drop 5) = _ at h
      cases htok : tokenOf (w.take 5) with
      | some t =>
        have hu : t.bits = w.take 5 := bits_of_tokenOf htok
        have hb : block bl bs (w.take 5) = (ins bl bs t).flatMap Token.bits := by
          rw [block, htok]
        rw [hb] at h
        obtain ⟨T', rfl, hR⟩ := tokens_of_prefix _ _ _ h
        obtain ⟨T₀, hw₀, hT₀⟩ := ih _ hlen _ rfl T' hR
        refine ⟨t :: T₀, ?_, by rw [List.flatMap_cons, hT₀]⟩
        rw [List.flatMap_cons, hu, ← hw₀, List.take_append_drop]
      | none =>
        exfalso
        have hb : block bl bs (w.take 5) = w.take 5 := by rw [block, htok]
        rw [hb] at h
        cases T with
        | nil =>
          have := congrArg List.length h
          simp only [List.length_append, List.length_take, List.flatMap_nil,
            List.length_nil] at this
          have : w.length ≠ 0 := fun h0 => hw (List.eq_nil_of_length_eq_zero h0)
          omega
        | cons t T =>
          rw [List.flatMap_cons] at h
          by_cases h5 : 5 ≤ w.length
          · obtain ⟨h₁, -⟩ := List.append_inj h (by rw [bits_length, List.length_take]; omega)
            rw [h₁, tokenOf_bits] at htok
            exact absurd htok (by simp)
          · have hd : w.drop 5 = [] := List.drop_eq_nil_of_le (by omega)
            have := congrArg List.length h
            simp only [hd, widen, blocksOfWidth_nil, List.flatMap_nil, List.append_nil,
              List.length_take, List.length_append, bits_length] at this
            omega

end Lax238815Proofs.OrdRenaming
