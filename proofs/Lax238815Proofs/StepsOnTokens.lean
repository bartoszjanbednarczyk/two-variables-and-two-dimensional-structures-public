import Mathlib.Tactic
import Lax238815.EqualConstants
import Lax238815.ArityReduction
import Lax238815.ConstantElimination
import Lax238815Proofs.CodeFacts
import Lax238815Proofs.FormulaFacts
import Lax238815Proofs.PolyTimeBasics
import Lax238815Proofs.PolyTimeClosure
import Lax238815Proofs.PolyTimeIteration

/-!
# Steps 1 to 3 of the reduction to Scott normal form, on tokens

Steps 1 to 3 of the reduction of Appendix A guess which constants are equal (Step 1), remove
the predicates of arity `0` or at least `3` (Step 2) and remove the constants (Step 3). This module
carries out these steps on the tokens of the codes of formulas, by functions on words
computable in polynomial time, and states what they compute in terms of formulas. It serves
the procedures of Fact 2.1 and of Corollary A.2. The parts:

* *Kernels*: a function applied to every piece of a word between separators, with a parameter
  word (`pt_pieces`, `pt_piecesK`), to every pair of pieces (`pt_loop2`), a case distinction
  (`pt_if`) and a test of the first letter (`pt_head`).
* *The lexer* (`lex`): a sequential transducer that inserts markers into the tokens of a
  formula, so that the atoms, their terms and the other tokens become pieces between
  separators (`lex_split`, `pieces_lex`).
* *The steps as formulas*: Step 2 with the lists `l2` (the main conjunct and the sentences
  `(♥)`), Step 3 made deterministic (`elimAtomFn`, `elimF`, `elim_elimF`) with the added
  conjuncts `addedList`, the output `phi3`, and the numbering `fnum` of the names of the
  output, an injective map (`fnum_injective`).
* *The steps on tokens*: the main conjunct (`mainW`), the sentences `(♥)` and the added
  conjuncts, each written out by a given function (`heartsWith`, `addedWith`), Steps 2 and 3
  together (`stepsW`, `stepsW_tokens`, `pt_stepsW`) and Step 1 for a guessed table of
  representatives (`renW`, `renW_tokens`, `pt_renW`).
* *The guess*: a table of representatives read from guessed tokens (`clean`, `guessOf`,
  `guessOf_isGuess`, `guessOf_lookup`), the table of a given guess (`tableT`, `clean_table`,
  `lookup_table`) and the bound on its length (`run_table`).
* *Codes*: tokens read from and written to binary words (`dec`, `dec_code`, `dec_bits`,
  `pt_dec`, `pt_enc`), where the reading `dec` agrees with the splitting `CodeFacts.toks`
  (`toks_eq_dec`), and the function `runF` of the procedure for Steps 1 to 3 with its
  polynomial-time proof (`pt_runF`, `runF_code`, `runF_table`).
-/

namespace Lax238815Proofs

open Lax434930.PolynomialTime
open Lax238815.Syntax Lax238815.Semantics Lax238815.OrderedStructures
open Lax238815.SentenceCodes Lax238815.PolynomialTime
open Lax238815.EqualConstants Lax238815.ArityReduction
open Lax238815.ConstantElimination

namespace StepsOnTokens

open Polynomial Lax238815Proofs.PolyTimeBasics Lax238815Proofs.PolyTimeClosure
open Lax238815Proofs.PolyTimeIteration
open Lax238815Proofs.FormulaFacts (atomList mem_atomList mem_atoms_bigAnd mem_atoms_hat
  atoms_hatAtom length_flatMap_le)
open Lax238815Proofs.CodeFacts (digit digits numTokens_eq isStopT isStopT_digits tokenOf_short)

/-- Tokens form a finite type. -/
@[instance_reducible] def tokFintype : Fintype Token := Fintype.ofEquiv _ CodeFacts.tokenEquiv.symm

attribute [local instance] tokFintype CodeFacts.tokenDecEq

/-- Pieces of a word between separators, each with a parameter word. -/
theorem mapAccum_piecesP {Γ Ξ Δ : Type} (p : Γ → Bool) (H : List (Γ ⊕ Ξ) → List Δ)
    (R : List Ξ) (c : List Unit) (w : List Γ) (o : List Δ)
    (hc : c.length = (w.filter p).length + 1) :
    (mapAccum (fun _ s => (afterSep p (lefts s)).map Sum.inl ++ (rights s).map Sum.inr)
      (fun _ s => H ((beforeSep p (lefts s)).map Sum.inl ++ (rights s).map Sum.inr)) c
      (w.map Sum.inl ++ R.map Sum.inr) o).2 =
      o ++ (w.splitOnP p).flatMap (fun u => H (u.map Sum.inl ++ R.map Sum.inr)) := by
  induction c generalizing w o with
  | nil => simp at hc
  | cons u c ih =>
      rw [MapAccum.mapAccum_cons, splitOnP_eq_cons p w]
      simp only [lefts_append, lefts_map_inl, lefts_map_inr, List.append_nil, rights_append,
        rights_map_inl, rights_map_inr, List.nil_append]
      cases hw : w.any p
      · have hnil : w.filter p = [] := by
          rw [List.filter_eq_nil_iff]
          intro a ha
          have := List.any_eq_false.1 hw a ha
          simpa using this
        have hc' : c = [] := by
          rw [hnil] at hc
          exact List.eq_nil_of_length_eq_zero (by simpa using hc)
        subst hc'
        simp
      · have hc' : c.length = ((afterSep p w).filter p).length + 1 := by
          have := length_filter_afterSep p w hw
          simp only [List.length_cons] at hc
          omega
        rw [ih (afterSep p w) _ hc']
        simp

/-- Mapping over pieces with a parameter is computable in polynomial time. -/
theorem pt_pieces {Ω Γ Ξ Δ : Type} [Fintype Γ] [Fintype Ξ] [Fintype Δ] (p : Γ → Bool)
    {H : List (Γ ⊕ Ξ) → List Δ} (hH : PolyTime H) {X : List Ω → List Γ} (hX : PolyTime X)
    {P : List Ω → List Ξ} (hP : PolyTime P) :
    PolyTime (fun w => ((X w).splitOnP p).flatMap
      (fun u => H (u.map Sum.inl ++ (P w).map Sum.inr))) := by
  obtain ⟨px, hpx⟩ := polyTime_length_le hX
  obtain ⟨pp, hpp⟩ := polyTime_length_le hP
  have hctr : PolyTime (fun w => () :: ((X w).filter p).map (fun _ => ())) :=
    polyTime_cons () (polyTime_comp (polyTime_comp hX (polyTime_filter p)) (polyTime_map _))
  have hinit : PolyTime (fun w => (X w).map Sum.inl ++ ((P w).map Sum.inr : List (Γ ⊕ Ξ))) :=
    polyTime_tagged hX hP
  have hupd : PolyTime (fun s : List (Γ ⊕ Ξ) =>
      (afterSep p (lefts s)).map Sum.inl ++ (rights s).map Sum.inr) :=
    polyTime_onLeft (polyTime_afterSep p)
  have hem : PolyTime (fun s : List (Γ ⊕ Ξ) =>
      H ((beforeSep p (lefts s)).map Sum.inl ++ (rights s).map Sum.inr)) :=
    polyTime_comp (polyTime_onLeft (polyTime_beforeSep p)) hH
  refine polyTime_of_eq (polyTime_mapAccum (Θ := Unit) (fun _ => hupd) (fun _ => hem) hctr hinit
    (q := px + pp) fun w k _ => ?_) fun w => ?_
  · have key : ∀ (l : List Unit) (s : List Γ), (l.foldl (fun s _ =>
        (afterSep p (lefts s)).map Sum.inl ++ (rights s).map Sum.inr)
        (s.map Sum.inl ++ (P w).map Sum.inr)).length ≤ s.length + (P w).length := by
      intro l
      induction l with
      | nil => intro s; simp
      | cons a l ih =>
          intro s
          simp only [List.foldl_cons, lefts_append, lefts_map_inl, lefts_map_inr,
            List.append_nil, rights_append, rights_map_inl, rights_map_inr, List.nil_append]
          exact (ih _).trans (by have := length_afterSep_le p s; omega)
    refine (key _ _).trans ?_
    rw [eval_add]
    exact Nat.add_le_add (hpx w) (hpp w)
  · rw [mapAccum_piecesP p H (P w) _ _ _ (by simp), List.nil_append]

/-- Mapping over pieces with a parameter, the piece and the parameter given separately. -/
theorem pt_piecesK {Ω Γ Ξ Δ : Type} [Fintype Γ] [Fintype Ξ] [Fintype Δ] (p : Γ → Bool)
    {K : List Γ → List Ξ → List Δ} (hK : PolyTime (fun z : List (Γ ⊕ Ξ) => K (lefts z) (rights z)))
    {X : List Ω → List Γ} (hX : PolyTime X) {P : List Ω → List Ξ} (hP : PolyTime P) :
    PolyTime (fun w => ((X w).splitOnP p).flatMap (fun u => K u (P w))) :=
  polyTime_of_eq (pt_pieces p hK hX hP) fun w => by simp

/-! ### The lexer -/

/-- Markers written between the pieces of a lexed formula. -/
inductive Mk
  | A
  | T
  | S
  | E
  deriving DecidableEq

/-- The markers form a finite type. -/
instance : Fintype Mk := ⟨{.A, .T, .S, .E}, by intro x; cases x <;> simp⟩

/-- Letters of lexed words: tokens and markers. -/
abbrev Sym := Token ⊕ Mk

/-- The states of the lexer. -/
inductive LS
  | s0
  | t2
  | t1
  | ordIdx
  | relName
  | relT
  | c2
  | c1
  | cr
  deriving DecidableEq

/-- The states of the lexer form a finite type. -/
instance : Fintype LS :=
  ⟨{.s0, .t2, .t1, .ordIdx, .relName, .relT, .c2, .c1, .cr}, by intro x; cases x <;> simp⟩

/-- The transitions of the lexer. -/
def lstep : LS → Token → LS
  | .s0, .eq => .t2
  | .s0, .le => .ordIdx
  | .s0, .succ => .ordIdx
  | .s0, .rel => .relName
  | .s0, _ => .s0
  | .ordIdx, .stop => .t2
  | .ordIdx, _ => .ordIdx
  | .relName, .stop => .relT
  | .relName, _ => .relName
  | .t2, .const => .c2
  | .t2, _ => .t1
  | .c2, .stop => .t1
  | .c2, _ => .c2
  | .t1, .const => .c1
  | .t1, _ => .s0
  | .c1, .stop => .s0
  | .c1, _ => .c1
  | .relT, .const => .cr
  | .relT, .stop => .s0
  | .relT, _ => .relT
  | .cr, .stop => .relT
  | .cr, _ => .cr

/-- What the lexer writes. -/
def lout : LS → Token → List Sym
  | .s0, .eq => [.inl .eq, .inr .T]
  | .s0, .le => [.inl .le]
  | .s0, .succ => [.inl .succ]
  | .s0, .rel => [.inl .rel]
  | .s0, t => [.inl t, .inr .A]
  | .ordIdx, .stop => [.inl .stop, .inr .T]
  | .ordIdx, t => [.inl t]
  | .relName, .stop => [.inl .stop, .inr .T]
  | .relName, t => [.inl t]
  | .t2, .const => [.inl .const]
  | .t2, t => [.inl t, .inr .T]
  | .c2, .stop => [.inl .stop, .inr .T]
  | .c2, t => [.inl t]
  | .t1, .const => [.inl .const]
  | .t1, t => [.inl t, .inr .T, .inr .A]
  | .c1, .stop => [.inl .stop, .inr .T, .inr .A]
  | .c1, t => [.inl t]
  | .relT, .const => [.inl .const]
  | .relT, .stop => [.inl .stop, .inr .T, .inr .A]
  | .relT, t => [.inl t, .inr .T]
  | .cr, .stop => [.inl .stop, .inr .T]
  | .cr, t => [.inl t]

/-- The lexer run from a state, without final output. -/
def lrun (q : LS) (w : List Token) : List Sym :=
  transduce lstep lout (fun _ => []) q w

/-- The state of the lexer after a word. -/
def lend (q : LS) (w : List Token) : LS := w.foldl lstep q

/-- The lexer: insert markers into the tokens of a formula. -/
def lex (w : List Token) : List Sym := lrun .s0 w

/-- The lexer output on a concatenation splits at the state reached after the first part. -/
theorem lrun_append (q : LS) (u v : List Token) :
    lrun q (u ++ v) = lrun q u ++ lrun (lend q u) v := by
  unfold lrun lend
  rw [transduce_append]

/-- The state of the lexer after a concatenation is reached in two successive stages. -/
theorem lend_append (q : LS) (u v : List Token) : lend q (u ++ v) = lend (lend q u) v := by
  simp [lend, List.foldl_append]

/-- The lexer output on a non-empty word is the output on its head and then on its tail. -/
@[simp] theorem lrun_cons (q : LS) (t : Token) (w : List Token) :
    lrun q (t :: w) = lout q t ++ lrun (lstep q t) w := rfl

/-- The lexer outputs nothing on the empty word. -/
@[simp] theorem lrun_nil (q : LS) : lrun q [] = [] := rfl

/-- The state of the lexer after a non-empty word is that after its tail, from the next state. -/
@[simp] theorem lend_cons (q : LS) (t : Token) (w : List Token) :
    lend q (t :: w) = lend (lstep q t) w := rfl

/-- The state of the lexer after the empty word is the starting state. -/
@[simp] theorem lend_nil (q : LS) : lend q [] = q := rfl

/-- States that read digits. -/
def DigitState (q : LS) : Prop := q = .ordIdx ∨ q = .relName ∨ q = .c2 ∨ q = .c1 ∨ q = .cr

/-- The lexer in a digit state copies digit tokens and stays in the same state. -/
theorem lrun_digits (q : LS) (hq : DigitState q) (l : List Bool) :
    lrun q (l.map digit) = (l.map digit).map Sum.inl ∧ lend q (l.map digit) = q := by
  induction l with
  | nil => simp
  | cons b l ih =>
      rcases hq with rfl | rfl | rfl | rfl | rfl <;> cases b <;>
        simp_all [digit, lstep, lout]

/-- The lexer in a digit state copies the digits of a number and then reads the `stop`. -/
theorem lrun_num (q : LS) (hq : DigitState q) (n : ℕ) :
    lrun q (numTokens n) = (digits n).map Sum.inl ++ lout q .stop ∧
      lend q (numTokens n) = lstep q .stop := by
  rw [numTokens_eq, lrun_append, lend_append]
  obtain ⟨h1, h2⟩ := lrun_digits q hq (Nat.bits n)
  simp only [digits] at *
  rw [h1, h2]
  simp

/-- The pieces of an atom, between which the lexer writes the marker `T`. -/
def atomPieces : Atom ℕ ℕ → List (List Token)
  | .eq s t => [[Token.eq], termTokens s, termTokens t]
  | .ord o s t => [ordTokens o, termTokens s, termTokens t]
  | .rel P ts => (Token.rel :: numTokens P) :: (ts.map termTokens ++ [[Token.stop]])

/-- Pieces, each followed by a marker. -/
def withMk (m : Mk) (L : List (List Token)) : List Sym :=
  L.flatMap (fun p => p.map Sum.inl ++ [Sum.inr m])

/-- An atom as the lexer writes it. -/
def atomLex (a : Atom ℕ ℕ) : List Sym := withMk .T (atomPieces a)

/-- The pieces of a formula between which the lexer writes the marker `A`. -/
def lexemes : Formula ℕ ℕ → List (List Sym)
  | .verum => [[.inl .verum]]
  | .atom a => [atomLex a]
  | .neg φ => [.inl .neg] :: lexemes φ
  | .and φ ψ => [.inl .and] :: (lexemes φ ++ lexemes ψ)
  | .or φ ψ => [.inl .or] :: (lexemes φ ++ lexemes ψ)
  | .ex v φ => [.inl .ex] :: [.inl (varToken v)] :: lexemes φ
  | .all v φ => [.inl .all] :: [.inl (varToken v)] :: lexemes φ
  | .exGe n v φ =>
      [.inl .exGe] :: ((numTokens n).map (fun t => [.inl t]) ++ [.inl (varToken v)] :: lexemes φ)

/-- The lexer run on the tokens of a term from the state `t2`. -/
theorem lrun_term2 (t : Term ℕ) :
    lrun .t2 (termTokens t) = (termTokens t).map Sum.inl ++ [.inr .T] ∧
      lend .t2 (termTokens t) = .t1 := by
  cases t with
  | var v => cases v <;> simp [termTokens, varToken, lstep, lout]
  | const c =>
      have h := lrun_num .c2 (by simp [DigitState]) c
      simp only [termTokens, lrun_cons, lend_cons]
      rw [show lstep .t2 .const = .c2 from rfl, h.1, h.2]
      simp [lstep, lout, numTokens_eq]

/-- The lexer run on the tokens of a term from the state `t1`. -/
theorem lrun_term1 (t : Term ℕ) :
    lrun .t1 (termTokens t) = (termTokens t).map Sum.inl ++ [.inr .T, .inr .A] ∧
      lend .t1 (termTokens t) = .s0 := by
  cases t with
  | var v => cases v <;> simp [termTokens, varToken, lstep, lout]
  | const c =>
      have h := lrun_num .c1 (by simp [DigitState]) c
      simp only [termTokens, lrun_cons, lend_cons]
      rw [show lstep .t1 .const = .c1 from rfl, h.1, h.2]
      simp [lstep, lout, numTokens_eq]

/-- The lexer run on the tokens of a term from the state `relT`. -/
theorem lrun_termR (t : Term ℕ) :
    lrun .relT (termTokens t) = (termTokens t).map Sum.inl ++ [.inr .T] ∧
      lend .relT (termTokens t) = .relT := by
  cases t with
  | var v => cases v <;> simp [termTokens, varToken, lstep, lout]
  | const c =>
      have h := lrun_num .cr (by simp [DigitState]) c
      simp only [termTokens, lrun_cons, lend_cons]
      rw [show lstep .relT .const = .cr from rfl, h.1, h.2]
      simp [lstep, lout, numTokens_eq]

/-- The lexer run on the tokens of a list of terms from `relT` marks each term with `T`. -/
theorem lrun_terms (ts : List (Term ℕ)) :
    lrun .relT (ts.flatMap termTokens) = withMk .T (ts.map termTokens) ∧
      lend .relT (ts.flatMap termTokens) = .relT := by
  induction ts with
  | nil => simp [withMk]
  | cons t ts ih =>
      rw [List.flatMap_cons, lrun_append, lend_append, (lrun_termR t).1, (lrun_termR t).2,
        ih.1, ih.2]
      simp [withMk]

/-- The lexer run on the tokens of an atom from `s0` gives its lexeme followed by `A`. -/
theorem lrun_atom (a : Atom ℕ ℕ) :
    lrun .s0 (atomTokens a) = atomLex a ++ [.inr .A] ∧ lend .s0 (atomTokens a) = .s0 := by
  cases a with
  | eq s t =>
      simp only [atomTokens, lrun_cons, lend_cons, lrun_append, lend_append]
      simp only [lstep, lout, (lrun_term2 s).1, (lrun_term2 s).2, (lrun_term1 t).1,
        (lrun_term1 t).2]
      simp [atomLex, atomPieces, withMk]
  | ord o s t =>
      cases o with
      | le i =>
          have h := lrun_num .ordIdx (by simp [DigitState]) i
          simp only [atomTokens, ordTokens, List.cons_append, lrun_cons, lend_cons,
            lrun_append, lend_append, lstep, h.1, h.2, (lrun_term2 s).1, (lrun_term2 s).2,
            (lrun_term1 t).1, (lrun_term1 t).2]
          simp [atomLex, atomPieces, withMk, lout, ordTokens, numTokens_eq]
      | succ i =>
          have h := lrun_num .ordIdx (by simp [DigitState]) i
          simp only [atomTokens, ordTokens, List.cons_append, lrun_cons, lend_cons,
            lrun_append, lend_append, lstep, h.1, h.2, (lrun_term2 s).1, (lrun_term2 s).2,
            (lrun_term1 t).1, (lrun_term1 t).2]
          simp [atomLex, atomPieces, withMk, lout, ordTokens, numTokens_eq]
  | rel P ts =>
      have h := lrun_num .relName (by simp [DigitState]) P
      simp only [atomTokens, lrun_cons, lend_cons, lrun_append, lend_append, lstep, h.1, h.2,
        (lrun_terms ts).1, (lrun_terms ts).2]
      simp [atomLex, atomPieces, withMk, lout, numTokens_eq]

/-- From the state `s0` the lexer marks every token of a number with `A` after it. -/
theorem lrun_numS0 (n : ℕ) :
    lrun .s0 (numTokens n) = (numTokens n).flatMap (fun t => [Sum.inl t, Sum.inr Mk.A]) ∧
      lend .s0 (numTokens n) = .s0 := by
  have h : ∀ l : List Bool, lrun .s0 (l.map digit) = (l.map digit).flatMap
      (fun t => [Sum.inl t, Sum.inr Mk.A]) ∧ lend .s0 (l.map digit) = .s0 := by
    intro l
    induction l with
    | nil => simp
    | cons b l ih => cases b <;> simp_all [digit, lstep, lout]
  rw [numTokens_eq, lrun_append, lend_append, digits, (h _).1, (h _).2]
  simp [lstep, lout]

/-- The lexer on the tokens of a formula. -/
theorem lrun_formula (φ : Formula ℕ ℕ) :
    lrun .s0 (tokens φ) = (lexemes φ).flatMap (· ++ [Sum.inr Mk.A]) ∧
      lend .s0 (tokens φ) = .s0 := by
  induction φ with
  | verum => simp [tokens, lexemes, lout, lstep]
  | atom a =>
      simp only [tokens, lexemes, (lrun_atom a).1, (lrun_atom a).2]
      simp
  | neg φ ih => simp [tokens, lexemes, lout, lstep, ih.1, ih.2]
  | and φ ψ ih₁ ih₂ =>
      simp only [tokens, lrun_cons, lend_cons, lrun_append, lend_append]
      simp [lout, lstep, ih₁.1, ih₁.2, ih₂.1, ih₂.2, lexemes]
  | or φ ψ ih₁ ih₂ =>
      simp only [tokens, lrun_cons, lend_cons, lrun_append, lend_append]
      simp [lout, lstep, ih₁.1, ih₁.2, ih₂.1, ih₂.2, lexemes]
  | ex v φ ih => cases v <;> simp [tokens, lexemes, lout, lstep, varToken, ih.1, ih.2]
  | all v φ ih => cases v <;> simp [tokens, lexemes, lout, lstep, varToken, ih.1, ih.2]
  | exGe n v φ ih =>
      simp only [tokens, lrun_cons, lend_cons, lrun_append, lend_append]
      rw [show lstep .s0 .exGe = .s0 from rfl, (lrun_numS0 n).1, (lrun_numS0 n).2]
      cases v <;> simp [lout, lstep, varToken, ih.1, ih.2, lexemes, List.flatMap_map]

/-- The marker `A`. -/
def isA : Sym → Bool
  | .inr .A => true
  | _ => false

/-- The marker `T`. -/
def isT : Sym → Bool
  | .inr .T => true
  | _ => false

/-- The marker `S`. -/
def isS : Sym → Bool
  | .inr .S => true
  | _ => false

/-- The marker `E`. -/
def isE : Sym → Bool
  | .inr .E => true
  | _ => false

/-- Words each followed by a separator split into these words and an empty last piece. -/
theorem splitOnP_flatMap_sep {Γ : Type} (p : Γ → Bool) (s : Γ) (hs : p s = true)
    (L : List (List Γ)) (hL : ∀ u ∈ L, ∀ x ∈ u, p x = false) :
    (L.flatMap (· ++ [s])).splitOnP p = L ++ [[]] := by
  induction L with
  | nil => rfl
  | cons u L ih =>
      have hu : ∀ x ∈ u, p x = false := hL u (by simp)
      rw [List.flatMap_cons, List.append_assoc, List.singleton_append, splitOnP_eq_cons,
        beforeSep_append_cons _ hu hs, afterSep_append_cons _ hu hs,
        ih fun v hv => hL v (by simp [hv])]
      have : (u ++ s :: L.flatMap (· ++ [s])).any p = true := by simp [hs]
      simp [this]

/-- No symbol of the lexeme of an atom is the marker `A`. -/
theorem isA_atomLex (a : Atom ℕ ℕ) : ∀ x ∈ atomLex a, isA x = false := by
  intro x hx
  simp only [atomLex, withMk, List.mem_flatMap, List.mem_append, List.mem_map,
    List.mem_singleton] at hx
  obtain ⟨p, _, ⟨t, _, rfl⟩ | rfl⟩ := hx <;> rfl

/-- No symbol of any lexeme of a formula is the marker `A`. -/
theorem isA_lexemes (φ : Formula ℕ ℕ) : ∀ u ∈ lexemes φ, ∀ x ∈ u, isA x = false := by
  induction φ with
  | verum => intro u hu x hx; simp [lexemes] at hu; subst hu; simp at hx; subst hx; rfl
  | atom a => intro u hu; simp [lexemes] at hu; subst hu; exact isA_atomLex a
  | neg φ ih =>
      intro u hu x hx
      simp only [lexemes, List.mem_cons] at hu
      rcases hu with rfl | hu
      · simp at hx; subst hx; rfl
      · exact ih u hu x hx
  | and φ ψ ih₁ ih₂ =>
      intro u hu x hx
      simp only [lexemes, List.mem_cons, List.mem_append] at hu
      rcases hu with rfl | hu | hu
      · simp at hx; subst hx; rfl
      · exact ih₁ u hu x hx
      · exact ih₂ u hu x hx
  | or φ ψ ih₁ ih₂ =>
      intro u hu x hx
      simp only [lexemes, List.mem_cons, List.mem_append] at hu
      rcases hu with rfl | hu | hu
      · simp at hx; subst hx; rfl
      · exact ih₁ u hu x hx
      · exact ih₂ u hu x hx
  | ex v φ ih =>
      intro u hu x hx
      simp only [lexemes, List.mem_cons] at hu
      rcases hu with rfl | rfl | hu
      · simp at hx; subst hx; rfl
      · simp at hx; subst hx; rfl
      · exact ih u hu x hx
  | all v φ ih =>
      intro u hu x hx
      simp only [lexemes, List.mem_cons] at hu
      rcases hu with rfl | rfl | hu
      · simp at hx; subst hx; rfl
      · simp at hx; subst hx; rfl
      · exact ih u hu x hx
  | exGe n v φ ih =>
      intro u hu x hx
      simp only [lexemes, List.mem_cons, List.mem_append, List.mem_map] at hu
      rcases hu with rfl | ⟨t, _, rfl⟩ | rfl | hu
      · simp at hx; subst hx; rfl
      · simp at hx; subst hx; rfl
      · simp at hx; subst hx; rfl
      · exact ih u hu x hx

/-- The lexed tokens of a formula split at the markers `A` into its lexemes. -/
theorem lex_split (φ : Formula ℕ ℕ) :
    (lex (tokens φ)).splitOnP isA = lexemes φ ++ [[]] := by
  rw [lex, (lrun_formula φ).1]
  exact splitOnP_flatMap_sep isA _ rfl _ (isA_lexemes φ)

/-! ### Replacing atoms by formulas -/

/-- Replace every atom by a formula. -/
def mapAtoms {ν κ ν' κ' : Type} (G : Atom ν κ → Formula ν' κ') : Formula ν κ → Formula ν' κ'
  | .verum => .verum
  | .atom a => G a
  | .neg φ => .neg (mapAtoms G φ)
  | .and φ ψ => .and (mapAtoms G φ) (mapAtoms G ψ)
  | .or φ ψ => .or (mapAtoms G φ) (mapAtoms G ψ)
  | .ex v φ => .ex v (mapAtoms G φ)
  | .all v φ => .all v (mapAtoms G φ)
  | .exGe n v φ => .exGe n v (mapAtoms G φ)

/-- Replacing atoms by formulas twice is replacing them once by the composed map. -/
theorem mapAtoms_mapAtoms {ν κ ν' κ' ν'' κ'' : Type} (G : Atom ν κ → Formula ν' κ')
    (G' : Atom ν' κ' → Formula ν'' κ'') (φ : Formula ν κ) :
    mapAtoms G' (mapAtoms G φ) = mapAtoms (fun a => mapAtoms G' (G a)) φ := by
  induction φ <;> simp [mapAtoms, *]

/-- Renaming the constants of a formula replaces each atom by its renamed atom. -/
theorem ren_eq_mapAtoms {ν κ : Type} (r : κ → κ) (φ : Formula ν κ) :
    ren r φ = mapAtoms (fun a => .atom (renAtom r a)) φ := by
  induction φ <;> simp [ren, mapAtoms, *]

/-- The formula `hat φ` is obtained from `φ` by replacing each atom by its hatted atom. -/
theorem hat_eq_mapAtoms {ν κ : Type} (φ : Formula ν κ) : hat φ = mapAtoms hatAtom φ := by
  induction φ <;> simp [hat, mapAtoms, *]

/-- Numbering a formula replaces each of its atoms by the numbered atom. -/
theorem number_eq_mapAtoms {ν κ : Type} (f : ν → ℕ) (g : κ → ℕ) (φ : Formula ν κ) :
    number f g φ = mapAtoms (fun a => .atom (numberAtom f g a)) φ := by
  induction φ <;> simp [number, mapAtoms, *]

/-- The atoms that start an atom in the tokens. -/
def isAtomStart : Token → Bool
  | .eq => true
  | .le => true
  | .succ => true
  | .rel => true
  | _ => false

/-! ### The elimination of constants, made deterministic -/

/-- The variable other than `v`. -/
def oth : Var → Var
  | .x => .y
  | .y => .x

/-- The shape of an atom with two terms. -/
inductive Shape (ν : Type)
  | eq
  | ord (o : OrdSym)
  | rel (P : ν)

/-- The atom of a shape with two terms. -/
def Shape.mk {ν κ : Type} : Shape ν → Term κ → Term κ → Atom ν κ
  | .eq, s, t => .eq s t
  | .ord o, s, t => .ord o s t
  | .rel P, s, t => .rel P [s, t]

/-- The shape over the names of Step 3. -/
def Shape.old {ν : Type} (κ : Type) : Shape ν → Shape (ν ⊕ κ)
  | .eq => .eq
  | .ord o => .ord o
  | .rel P => .rel (.inl P)

variable {ν κ : Type}

/-- Moving a shape to its old name commutes with building an atom from two terms. -/
theorem oldAtom_mk (sh : Shape ν) (s t : Term κ) :
    oldAtom (sh.mk s t) = (sh.old κ).mk s t := by cases sh <;> rfl

/-- The terms of an atom built from a shape and two terms are these two terms. -/
theorem terms_mk (sh : Shape ν) (s t : Term κ) : (sh.mk s t).terms = [s, t] := by
  cases sh <;> rfl

/-- Replacing a constant in an atom built from a shape acts on its two terms. -/
theorem replAtom_mk [DecidableEq κ] (c : κ) (u : Var) (sh : Shape ν) (s t : Term κ) :
    replAtom c u (sh.mk s t) = sh.mk (replTerm c u s) (replTerm c u t) := by cases sh <;> rfl

/-- The constants of an atom built from a shape are those of its two terms. -/
theorem consts_mk (sh : Shape ν) (s t : Term κ) :
    (sh.mk s t).consts = s.consts ∪ t.consts := by
  ext c; simp [Atom.consts, terms_mk]

/-- The variables of an atom built from a shape are those of its two terms. -/
theorem vars_mk (sh : Shape ν) (s t : Term κ) : (sh.mk s t).vars = s.vars ∪ t.vars := by
  ext c; simp [Atom.vars, terms_mk]

/-- The other variable differs from the given one. -/
theorem oth_ne (v : Var) : oth v ≠ v := by cases v <;> simp [oth]

/-- Step 3 on an atom with two terms: a first constant is replaced by a variable that does not
occur, the first such of `x` and `y`. -/
def elim2 [DecidableEq κ] (sh : Shape ν) : Term κ → Term κ → Formula (ν ⊕ κ) κ
  | .var a, .var b => .atom (oldAtom (sh.mk (.var a) (.var b)))
  | .const c, .var b =>
      .ex (oth b) (.and (mark c (oth b)) (.atom (oldAtom (sh.mk (.var (oth b)) (.var b)))))
  | .var a, .const c =>
      .ex (oth a) (.and (mark c (oth a)) (.atom (oldAtom (sh.mk (.var a) (.var (oth a))))))
  | .const c, .const d =>
      if c = d then .ex .x (.and (mark c .x) (.atom (oldAtom (sh.mk (.var .x) (.var .x)))))
      else .ex .x (.and (mark c .x)
        (.ex .y (.and (mark d .y) (.atom (oldAtom (sh.mk (.var .x) (.var .y)))))))

/-- Step 3 on an atom with one term. -/
def elim1 [DecidableEq κ] (P : ν) : Term κ → Formula (ν ⊕ κ) κ
  | .var a => .atom (oldAtom (.rel P [.var a]))
  | .const c => .ex .x (.and (mark c .x) (.atom (oldAtom (.rel P [.var .x]))))

/-- Step 3 on an atom with at most two terms. -/
def elimAtomFn [DecidableEq κ] : Atom ν κ → Formula (ν ⊕ κ) κ
  | .eq s t => elim2 .eq s t
  | .ord o s t => elim2 (.ord o) s t
  | .rel P [t] => elim1 P t
  | .rel P [s, t] => elim2 (.rel P) s t
  | .rel P ts => .atom (oldAtom (.rel P ts))

/-- The formula `elim2` eliminates the constants of a binary atom. -/
theorem elimAtom_elim2 [DecidableEq κ] (sh : Shape ν) (s t : Term κ) :
    ElimAtom (sh.mk s t) (elim2 sh s t) := by
  have hdone : ∀ a b : Var, ElimAtom (sh.mk (Term.var a : Term κ) (.var b))
      (.atom (oldAtom (sh.mk (Term.var a : Term κ) (.var b)))) := fun a b =>
    ElimAtom.done _ (by rw [consts_mk]; simp [Term.consts])
  cases s with
  | var a =>
      cases t with
      | var b => exact hdone a b
      | const c =>
          refine ElimAtom.step _ c (oth a) _ (by rw [consts_mk]; simp [Term.consts])
            (by rw [vars_mk]; simpa [Term.vars] using (oth_ne a)) ?_
          rw [replAtom_mk]
          simpa [replTerm] using hdone a (oth a)
  | const c =>
      cases t with
      | var b =>
          refine ElimAtom.step _ c (oth b) _ (by rw [consts_mk]; simp [Term.consts])
            (by rw [vars_mk]; simpa [Term.vars] using (oth_ne b)) ?_
          rw [replAtom_mk]
          simpa [replTerm] using hdone (oth b) b
      | const d =>
          by_cases hcd : c = d
          · subst hcd
            simp only [elim2, if_true]
            refine ElimAtom.step _ c .x _ (by rw [consts_mk]; simp [Term.consts])
              (by rw [vars_mk]; simp [Term.vars]) ?_
            rw [replAtom_mk]
            simpa [replTerm] using hdone .x .x
          · simp only [elim2, if_neg hcd]
            refine ElimAtom.step _ c .x _ (by rw [consts_mk]; simp [Term.consts])
              (by rw [vars_mk]; simp [Term.vars]) ?_
            rw [replAtom_mk]
            have hdc : ¬ d = c := fun h => hcd h.symm
            simp only [replTerm, if_true, if_neg hdc]
            refine ElimAtom.step _ d .y _ (by rw [consts_mk]; simp [Term.consts])
              (by rw [vars_mk]; simp [Term.vars]) ?_
            rw [replAtom_mk]
            simpa [replTerm] using hdone .x .y

/-- The formula `elim1` eliminates the constant of a unary atom. -/
theorem elimAtom_elim1 [DecidableEq κ] (P : ν) (t : Term κ) :
    ElimAtom (.rel P [t]) (elim1 P t) := by
  cases t with
  | var a => exact ElimAtom.done _ (by ext c; simp [Atom.consts, Atom.terms, Term.consts])
  | const c =>
      refine ElimAtom.step _ c .x _ (by simp [Atom.consts, Atom.terms, Term.consts])
        (by simp [Atom.vars, Atom.terms, Term.vars]) ?_
      have hr : replAtom c Var.x (Atom.rel P [Term.const c]) = Atom.rel P [Term.var .x] := by
        simp [replAtom, replTerm]
      rw [hr]
      exact ElimAtom.done _ (by ext d; simp [Atom.consts, Atom.terms, Term.consts])

/-- The function `elimAtomFn` eliminates the constants of every atom with at most two terms. -/
theorem elimAtom_fn [DecidableEq κ] (γ : Atom ν κ) (h : γ.terms.length ≤ 2) :
    ElimAtom γ (elimAtomFn γ) := by
  cases γ with
  | eq s t => exact elimAtom_elim2 Shape.eq s t
  | ord o s t => exact elimAtom_elim2 (Shape.ord o) s t
  | rel P ts =>
      match ts, h with
      | [], _ => exact ElimAtom.done _ (by ext d; simp [Atom.consts, Atom.terms])
      | [t], _ => exact elimAtom_elim1 P t
      | [s, t], _ => exact elimAtom_elim2 (Shape.rel P) s t
      | _ :: _ :: _ :: _, h => simp [Atom.terms] at h

/-- Step 3 on a formula. -/
def elimF [DecidableEq κ] (φ : Formula ν κ) : Formula (ν ⊕ κ) κ := mapAtoms elimAtomFn φ

/-- The formula `elimF φ` eliminates the constants of `φ` if its atoms have two terms at most. -/
theorem elim_elimF [DecidableEq κ] (φ : Formula ν κ)
    (h : ∀ a ∈ φ.atoms, a.terms.length ≤ 2) : Elim φ (elimF φ) := by
  induction φ with
  | verum => exact Elim.verum
  | atom a => exact Elim.atom _ _ (elimAtom_fn a (h a rfl))
  | neg φ ih => exact Elim.neg _ _ (ih h)
  | and φ ψ ih₁ ih₂ =>
      exact Elim.and _ _ _ _ (ih₁ fun a ha => h a (Or.inl ha)) (ih₂ fun a ha => h a (Or.inr ha))
  | or φ ψ ih₁ ih₂ =>
      exact Elim.or _ _ _ _ (ih₁ fun a ha => h a (Or.inl ha)) (ih₂ fun a ha => h a (Or.inr ha))
  | ex v φ ih => exact Elim.ex _ _ _ (ih h)
  | all v φ ih => exact Elim.all _ _ _ (ih h)
  | exGe n v φ ih => exact Elim.exGe _ _ _ _ (ih h)

/-! ### The numbering of the names of the output -/

/-- The number of an atom: the bits of its code and a final `1`. -/
def atomNum (γ : Atom ℕ ℕ) : ℕ := binValue ((atomTokens γ).flatMap Token.bits ++ [true])

/-- The number of the name of a fresh atom determines the atom. -/
theorem atomNum_injective : Function.Injective atomNum := by
  intro a b h
  have h1 := congrArg Nat.bits h
  simp only [atomNum, bits_binValue_append_true, List.append_cancel_right_eq] at h1
  have h2 := CodeFacts.flatMap_bits_injective h1
  exact Formula.atom.inj (CodeFacts.tokens_injective (a₁ := .atom a) (a₂ := .atom b) h2)

/-- The numbering of the names of the output: the old names, the names `P_γ` of Step 2 and
the names `P_c` of Step 3 by three residues modulo `8`. -/
def fnum : (ℕ ⊕ Atom ℕ ℕ) ⊕ ℕ → ℕ
  | .inl (.inl P) => 8 * P + 4
  | .inl (.inr γ) => 8 * atomNum γ + 5
  | .inr c => 8 * c + 6

/-- The numbering of the names of the output is injective. -/
theorem fnum_injective : Function.Injective fnum := by
  rintro ((P | γ) | c) ((P' | γ') | c') h <;> simp only [fnum] at h <;> try omega
  · rw [show P = P' by omega]
  · rw [atomNum_injective (by omega : atomNum γ = atomNum γ')]
  · rw [show c = c' by omega]

/-! ### The output of a run, as a formula -/

/-- The tokens of a formula with its atoms replaced, from the lexemes. -/
theorem flatMap_lexemes (G : Atom ℕ ℕ → Formula ℕ ℕ) (H : List Sym → List Token)
    (φ : Formula ℕ ℕ) (hA : ∀ a ∈ atomList φ, H (atomLex a) = tokens (G a))
    (hT : ∀ t, isAtomStart t = false → t ≠ Token.const → H [Sum.inl t] = [t]) :
    (lexemes φ).flatMap H = tokens (mapAtoms G φ) := by
  have hv : H [Sum.inl Token.verum] = [Token.verum] := hT _ rfl (by decide)
  have hn : H [Sum.inl Token.neg] = [Token.neg] := hT _ rfl (by decide)
  have ha : H [Sum.inl Token.and] = [Token.and] := hT _ rfl (by decide)
  have ho : H [Sum.inl Token.or] = [Token.or] := hT _ rfl (by decide)
  have he : H [Sum.inl Token.ex] = [Token.ex] := hT _ rfl (by decide)
  have hl : H [Sum.inl Token.all] = [Token.all] := hT _ rfl (by decide)
  have hg : H [Sum.inl Token.exGe] = [Token.exGe] := hT _ rfl (by decide)
  have hx : H [Sum.inl Token.x] = [Token.x] := hT _ rfl (by decide)
  have hy : H [Sum.inl Token.y] = [Token.y] := hT _ rfl (by decide)
  have hs : H [Sum.inl Token.stop] = [Token.stop] := hT _ rfl (by decide)
  have h0 : H [Sum.inl Token.zero] = [Token.zero] := hT _ rfl (by decide)
  have h1 : H [Sum.inl Token.one] = [Token.one] := hT _ rfl (by decide)
  induction φ with
  | verum => simp [lexemes, mapAtoms, tokens, hv]
  | atom a => simpa [lexemes, mapAtoms] using hA a (by simp [atomList])
  | neg φ ih => simp [lexemes, mapAtoms, tokens, hn, ih (fun a h => hA a (by simpa [atomList]))]
  | and φ ψ ih₁ ih₂ =>
      simp [lexemes, mapAtoms, tokens, ha, ih₁ (fun a h => hA a (by simp [atomList, h])),
        ih₂ (fun a h => hA a (by simp [atomList, h]))]
  | or φ ψ ih₁ ih₂ =>
      simp [lexemes, mapAtoms, tokens, ho, ih₁ (fun a h => hA a (by simp [atomList, h])),
        ih₂ (fun a h => hA a (by simp [atomList, h]))]
  | ex v φ ih =>
      cases v <;> simp [lexemes, mapAtoms, tokens, he, hx, hy,
        ih (fun a h => hA a (by simpa [atomList])), varToken]
  | all v φ ih =>
      cases v <;> simp [lexemes, mapAtoms, tokens, hl, hx, hy,
        ih (fun a h => hA a (by simpa [atomList])), varToken]
  | exGe n v φ ih =>
      have hnum : (numTokens n).flatMap (fun t => H [Sum.inl t]) = numTokens n := by
        rw [numTokens_eq]
        simp only [List.flatMap_append, digits, List.flatMap_map]
        have : ∀ l : List Bool, l.flatMap (fun b => H [Sum.inl (digit b)]) = l.map digit := by
          intro l
          induction l with
          | nil => rfl
          | cons b l ih =>
            rw [List.flatMap_cons, List.map_cons, ih]
            cases b <;> simp [digit, h0, h1]
        rw [this]
        simp [hs]
      cases v <;> simp [lexemes, mapAtoms, tokens, hg, hx, hy,
        ih (fun a h => hA a (by simpa [atomList])), varToken, List.flatMap_map, hnum]

/-- The lexemes of a formula, when only atoms count, give its atoms. -/
theorem flatMap_lexemes_atoms {Δ : Type} (H : List Sym → List Δ)
    (hT : ∀ t, isAtomStart t = false → t ≠ Token.const → H [Sum.inl t] = []) (φ : Formula ℕ ℕ) :
    (lexemes φ).flatMap H = (atomList φ).flatMap (fun a => H (atomLex a)) := by
  induction φ with
  | verum => simp [lexemes, atomList, hT Token.verum rfl (by decide)]
  | atom a => simp [lexemes, atomList]
  | neg φ ih => simp [lexemes, atomList, ih, hT Token.neg rfl (by decide)]
  | and φ ψ ih₁ ih₂ => simp [lexemes, atomList, ih₁, ih₂, hT Token.and rfl (by decide)]
  | or φ ψ ih₁ ih₂ => simp [lexemes, atomList, ih₁, ih₂, hT Token.or rfl (by decide)]
  | ex v φ ih =>
      cases v <;> simp [lexemes, atomList, ih, varToken, hT Token.ex rfl (by decide),
        hT Token.x rfl (by decide), hT Token.y rfl (by decide)]
  | all v φ ih =>
      cases v <;> simp [lexemes, atomList, ih, varToken, hT Token.all rfl (by decide),
        hT Token.x rfl (by decide), hT Token.y rfl (by decide)]
  | exGe n v φ ih =>
      have hnum : (numTokens n).flatMap (fun t => H [Sum.inl t]) = [] := by
        rw [List.flatMap_eq_nil_iff]
        intro t ht
        rw [numTokens_eq] at ht
        simp only [digits, List.mem_append, List.mem_map, List.mem_singleton] at ht
        rcases ht with ⟨b, _, rfl⟩ | rfl
        · cases b
          · exact hT _ rfl (by decide)
          · exact hT _ rfl (by decide)
        · exact hT _ rfl (by decide)
      cases v <;> simp [lexemes, atomList, ih, varToken, List.flatMap_map, hnum,
        hT Token.exGe rfl (by decide), hT Token.x rfl (by decide), hT Token.y rfl (by decide)]

/-- Kernels over the lexed tokens of a formula that only see atoms. -/
theorem pieces_lex {Δ : Type} (H : List Sym → List Δ) (h0 : H [] = [])
    (hT : ∀ t, isAtomStart t = false → t ≠ Token.const → H [Sum.inl t] = []) (φ : Formula ℕ ℕ) :
    ((lex (tokens φ)).splitOnP isA).flatMap H = (atomList φ).flatMap (fun a => H (atomLex a)) := by
  rw [lex_split, List.flatMap_append, flatMap_lexemes_atoms H hT]
  simp [h0]

/-- Kernels over the lexed tokens of a formula that keep the other lexemes. -/
theorem pieces_lex_map (G : Atom ℕ ℕ → Formula ℕ ℕ) (H : List Sym → List Token) (h0 : H [] = [])
    (φ : Formula ℕ ℕ) (hA : ∀ a ∈ atomList φ, H (atomLex a) = tokens (G a))
    (hT : ∀ t, isAtomStart t = false → t ≠ Token.const → H [Sum.inl t] = [t]) :
    ((lex (tokens φ)).splitOnP isA).flatMap H = tokens (mapAtoms G φ) := by
  rw [lex_split, List.flatMap_append, flatMap_lexemes G H φ hA hT]
  simp [h0]

/-- Words, each followed by a separator, split at the separators. -/
theorem split_sep {α Γ : Type} (p : Γ → Bool) (s : Γ) (hs : p s = true) (F : α → List Γ)
    (L : List α) (hF : ∀ a ∈ L, ∀ x ∈ F a, p x = false) :
    (L.flatMap (fun a => F a ++ [s])).splitOnP p = L.map F ++ [[]] := by
  have : L.flatMap (fun a => F a ++ [s]) = (L.map F).flatMap (· ++ [s]) := by
    simp [List.flatMap_map]
  rw [this, splitOnP_flatMap_sep p s hs]
  intro u hu x hx
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hu
  exact hF a ha x hx

/-- The lexeme of an atom splits at the markers `T` into the lexed pieces of the atom. -/
theorem atomLex_split (a : Atom ℕ ℕ) :
    (atomLex a).splitOnP isT = (atomPieces a).map (List.map Sum.inl) ++ [[]] := by
  rw [atomLex, withMk]
  refine split_sep isT (Sum.inr Mk.T) rfl (List.map Sum.inl) _ ?_
  intro p _ x hx
  obtain ⟨t, _, rfl⟩ := List.mem_map.1 hx
  rfl

/-- The tokens of the lexeme of an atom are the tokens of the atom. -/
theorem lefts_atomLex (a : Atom ℕ ℕ) : lefts (atomLex a) = atomTokens a := by
  cases a with
  | eq s t => simp [atomLex, withMk, atomPieces, atomTokens]
  | ord o s t => simp [atomLex, withMk, atomPieces, atomTokens]
  | rel P ts =>
      simp only [atomLex, withMk, atomPieces, atomTokens, List.flatMap_cons, lefts_append,
        lefts_map_inl, List.flatMap_append, List.flatMap_map]
      have : ∀ l : List (Term ℕ), lefts (l.flatMap (fun a => (termTokens a).map Sum.inl ++
          [(Sum.inr Mk.T : Sym)])) = l.flatMap termTokens := by
        intro l
        induction l with
        | nil => rfl
        | cons t l ih => simp [ih]
      simp [this]

/-- Keeping the left letters of a sum word is computable in polynomial time. -/
theorem polyTime_lefts {Γ Ω : Type} [Fintype Γ] [Fintype Ω] :
    PolyTime (lefts : List (Γ ⊕ Ω) → List Γ) :=
  polyTime_of_eq (polyTime_filterMap _) fun _ => rfl

/-- Keeping the right letters of a sum word is computable in polynomial time. -/
theorem polyTime_rights {Γ Ω : Type} [Fintype Γ] [Fintype Ω] :
    PolyTime (rights : List (Γ ⊕ Ω) → List Ω) :=
  polyTime_of_eq (polyTime_filterMap _) fun _ => rfl

/-- A case distinction on a condition computed in polynomial time. -/
theorem pt_if {Γ Δ : Type} [Fintype Δ] (c : List Γ → Bool) (hc : PolyTime (fun w => [c w]))
    {f g : List Γ → List Δ} (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime (fun w => if c w = true then f w else g w) :=
  polyTime_of_eq (polyTime_cond hc hf hg) fun w => by cases c w <;> simp

/-- A condition on the first letter is computed in polynomial time. -/
theorem pt_head {Γ Ω : Type} [Fintype Ω] (p : Option Ω → Bool) {f : List Γ → List Ω}
    (hf : PolyTime f) : PolyTime (fun w => [p (f w).head?]) :=
  polyTime_comp hf (polyTime_ofHead (fun o => [p o]))

/-- Two nested loops over pieces. -/
theorem pt_loop2 {Ω Γ Γ' Δ : Type} [Fintype Γ] [Fintype Γ'] [Fintype Δ] (p : Γ → Bool)
    (q : Γ' → Bool) {K : List Γ → List Γ' → List Δ}
    (hK : PolyTime (fun z : List (Γ ⊕ Γ') => K (lefts z) (rights z)))
    {X : List Ω → List Γ} (hX : PolyTime X) {Y : List Ω → List Γ'} (hY : PolyTime Y) :
    PolyTime (fun w => ((X w).splitOnP p).flatMap
      (fun u => ((Y w).splitOnP q).flatMap (fun v => K u v))) := by
  have hK' : PolyTime (fun z : List (Γ' ⊕ Γ) => K (rights z) (lefts z)) :=
    polyTime_of_eq (polyTime_comp (polyTime_map Sum.swap) hK) fun z => by simp
  have hin : PolyTime (fun z : List (Γ ⊕ Γ') =>
      ((rights z).splitOnP q).flatMap (fun v => K (lefts z) v)) :=
    pt_piecesK q (K := fun v u => K u v) hK' polyTime_rights polyTime_lefts
  exact pt_piecesK p (K := fun u P => (P.splitOnP q).flatMap (fun v => K u v)) hin hX hY

/-- The constant of a term, if it is one. -/
def termConst : Term κ → Option κ
  | .var _ => none
  | .const c => some c

/-- A term has the constant `c` exactly when `c` is among the constants of the term. -/
theorem termConst_eq_some (t : Term κ) (c : κ) : termConst t = some c ↔ c ∈ t.consts := by
  cases t <;> simp [termConst, Term.consts, eq_comm]

/-- The constants of a formula, in order and with repetitions. -/
def constList (φ : Formula ν κ) : List κ :=
  (atomList φ).flatMap (fun a => a.terms.filterMap termConst)

/-- A constant is in the list of constants of a formula iff it is a constant of the formula. -/
theorem mem_constList (φ : Formula ν κ) (c : κ) : c ∈ constList φ ↔ c ∈ φ.consts := by
  simp only [constList, List.mem_flatMap, List.mem_filterMap, mem_atomList, termConst_eq_some]
  rfl

/-- The terms that substitutions take as values. -/
def termList (φ : Formula ν κ) : List (Term κ) :=
  Term.x :: Term.y :: (constList φ).map Term.const

/-- The substitution `x ↦ s`, `y ↦ t`. -/
def substOf (s t : Term κ) : Var → Term κ
  | .x => s
  | .y => t

/-- All substitutions, as pairs of values. -/
def subsList (φ : Formula ν κ) : List (Term κ × Term κ) :=
  (termList φ).flatMap (fun s => (termList φ).map (fun t => (s, t)))

/-- A term is in the list of terms of a formula iff it is a variable or a constant of it. -/
theorem mem_termList (φ : Formula ν κ) (t : Term κ) :
    t ∈ termList φ ↔ (∃ v, t = Term.var v) ∨ ∃ c ∈ φ.consts, t = Term.const c := by
  simp only [termList, List.mem_cons, List.mem_map, mem_constList]
  constructor
  · rintro (rfl | rfl | ⟨c, hc, rfl⟩)
    · exact Or.inl ⟨.x, rfl⟩
    · exact Or.inl ⟨.y, rfl⟩
    · exact Or.inr ⟨c, hc, rfl⟩
  · rintro (⟨v, rfl⟩ | ⟨c, hc, rfl⟩)
    · cases v
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨c, hc, rfl⟩)

/-- A pair is in the list of substitutions iff both its terms are in the list of terms. -/
theorem mem_subsList (φ : Formula ν κ) (p : Term κ × Term κ) :
    p ∈ subsList φ ↔ p.1 ∈ termList φ ∧ p.2 ∈ termList φ := by
  obtain ⟨s, t⟩ := p
  simp [subsList]

/-- Every pair of the list of substitutions gives a substitution of the formula. -/
theorem isSubst_substOf {φ : Formula ν κ} {p : Term κ × Term κ} (hp : p ∈ subsList φ) :
    IsSubst φ (substOf p.1 p.2) := by
  rw [mem_subsList, mem_termList, mem_termList] at hp
  intro v
  cases v
  · rcases hp.1 with ⟨v', h⟩ | ⟨c, hc, h⟩
    · exact Or.inl ⟨v', h⟩
    · exact Or.inr ⟨c, hc, h⟩
  · rcases hp.2 with ⟨v', h⟩ | ⟨c, hc, h⟩
    · exact Or.inl ⟨v', h⟩
    · exact Or.inr ⟨c, hc, h⟩

/-- A substitution of the formula is rebuilt from the pair of its values on `x` and `y`. -/
theorem substOf_of_isSubst {φ : Formula ν κ} {ρ : Var → Term κ} (hρ : IsSubst φ ρ) :
    (ρ .x, ρ .y) ∈ subsList φ ∧ substOf (ρ .x) (ρ .y) = ρ := by
  refine ⟨(mem_subsList φ _).2 ⟨(mem_termList φ _).2 (hρ .x), (mem_termList φ _).2 (hρ .y)⟩,
    ?_⟩
  funext v
  cases v <;> rfl

/-- The atoms of arity `0` or at least `3`. -/
def isGammaAtom : Atom ν κ → Bool
  | .rel _ ts => decide (ts.length = 0 ∨ 3 ≤ ts.length)
  | _ => false

/-- The atoms of `Γ`, in order and with repetitions. -/
def gammaList (φ : Formula ν κ) : List (Atom ν κ) := (atomList φ).filter isGammaAtom

/-- An atom is in the list `gammaList φ` if and only if it is in `Γ(φ)`. -/
theorem mem_gammaList (φ : Formula ν κ) (γ : Atom ν κ) : γ ∈ gammaList φ ↔ γ ∈ Gamma φ := by
  simp only [gammaList, List.mem_filter, mem_atomList, Gamma, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h, hg⟩
    refine ⟨h, ?_⟩
    cases γ with
    | eq => simp [isGammaAtom] at hg
    | ord => simp [isGammaAtom] at hg
    | rel R ts => exact ⟨R, ts, rfl, by simpa [isGammaAtom] using hg⟩
  · rintro ⟨h, R, ts, rfl, hts⟩
    exact ⟨h, by simpa [isGammaAtom] using hts⟩

/-- The atoms of `Γ⁺`, in order and with repetitions. -/
def g1List (φ : Formula ν κ) : List (Atom ν κ) :=
  (gammaList φ).flatMap (fun γ => (subsList φ).map (fun p => substAtom (substOf p.1 p.2) γ))

/-- An atom is in the list `g1List φ` if and only if it is in `Γ⁺(φ)`. -/
theorem mem_g1List (φ : Formula ν κ) (γ : Atom ν κ) : γ ∈ g1List φ ↔ γ ∈ GammaPlus φ := by
  simp only [g1List, List.mem_flatMap, List.mem_map, mem_gammaList, GammaPlus,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨γ₀, hγ₀, p, hp, rfl⟩
    exact ⟨γ₀, hγ₀, _, isSubst_substOf hp, rfl⟩
  · rintro ⟨γ₀, hγ₀, ρ, hρ, rfl⟩
    obtain ⟨hp, he⟩ := substOf_of_isSubst hρ
    exact ⟨γ₀, hγ₀, _, hp, by rw [he]⟩

/-- The sentences `(♥)`, in order and with repetitions. -/
def heartList (φ : Formula ν κ) : List (Formula (ν ⊕ Atom ν κ) κ) :=
  (g1List φ).flatMap (fun γ => (subsList φ).map (fun p => heart γ (substOf p.1 p.2)))

/-- The conjuncts of the output of Step 2. -/
def l2 (φ : Formula ν κ) : List (Formula (ν ⊕ Atom ν κ) κ) :=
  Formula.all .x (.all .y (hat φ)) :: heartList φ

/-- The conjuncts added at the end of Step 3, in order and with repetitions. -/
def addedList {μ : Type} [DecidableEq κ] (cs : List κ) : List (Formula (μ ⊕ κ) κ) :=
  cs.flatMap (fun c => [someMark c, oneMark c]) ++
    cs.flatMap (fun c => cs.flatMap (fun d => if c = d then [] else [apartMarks c d]))

/-- A conjunct is in `addedList` for the constants of `φ₂` iff it is added by Step 3. -/
theorem mem_addedList {μ : Type} [DecidableEq κ] (φ₂ : Formula μ κ) (cs : List κ)
    (hcs : ∀ c, c ∈ cs ↔ c ∈ φ₂.consts) (σ : Formula (μ ⊕ κ) κ) :
    σ ∈ addedList cs ↔ σ ∈ Added φ₂ := by
  simp only [addedList, Added, Set.mem_ofPred_eq, List.mem_append, List.mem_flatMap,
    List.mem_cons, List.not_mem_nil, or_false, hcs]
  constructor
  · rintro (⟨c, hc, h⟩ | ⟨c, hc, d, hd, h⟩)
    · exact Or.inl ⟨c, hc, h⟩
    · by_cases hcd : c = d
      · simp [hcd] at h
      · simp only [hcd, if_false, List.mem_singleton] at h
        exact Or.inr ⟨c, hc, d, hd, hcd, h⟩
  · rintro (⟨c, hc, h⟩ | ⟨c, hc, d, hd, hcd, h⟩)
    · exact Or.inl ⟨c, hc, h⟩
    · exact Or.inr ⟨c, hc, d, hd, by simp [hcd, h]⟩

/-- The output of Step 3. -/
def phi3 [DecidableEq κ] (φ : Formula ν κ) : Formula ((ν ⊕ Atom ν κ) ⊕ κ) κ :=
  Formula.bigAnd (elimF (Formula.bigAnd (l2 φ)) :: addedList (constList φ))

/-- The atoms of a sentence `(♥)`. -/
theorem atoms_heart (γ : Atom ν κ) (ρ : Var → Term κ) :
    (heart γ ρ).atoms = {Atom.rel (Sum.inr (substAtom ρ γ)) [Term.x, Term.y],
      Atom.rel (Sum.inr γ) [ρ Var.x, ρ Var.y]} := by
  ext b
  simp only [heart, Formula.iff, Formula.imp, fresh, Formula.rel, Formula.atoms, Set.mem_union,
    Set.mem_singleton_iff, Set.mem_insert_iff]
  tauto

/-- Every atom of the conjunction of the list `l2 φ` has at most two terms. -/
theorem terms_l2 (φ : Formula ν κ) :
    ∀ a ∈ (Formula.bigAnd (l2 φ)).atoms, a.terms.length ≤ 2 := by
  intro a ha
  obtain ⟨σ, hσ, haσ⟩ := (mem_atoms_bigAnd _ a).1 ha
  simp only [l2, heartList, List.mem_cons, List.mem_flatMap, List.mem_map] at hσ
  rcases hσ with rfl | ⟨γ, _, p, _, rfl⟩
  · simp only [Formula.atoms] at haσ
    obtain ⟨b, _, hb⟩ := (mem_atoms_hat φ a).1 haσ
    rcases atoms_hatAtom b a hb with ⟨s, t, _, rfl⟩ | ⟨o, s, t, _, rfl⟩ |
      ⟨R, ts, _, hts, rfl⟩ | ⟨R, ts, _, _, rfl⟩
    · simp [Atom.terms]
    · simp [Atom.terms]
    · simp only [Atom.terms]; omega
    · simp [Atom.terms]
  · rw [atoms_heart] at haσ
    rcases haσ with rfl | rfl <;> simp [Atom.terms]

/-- The output of a run for the guess `r`, as a formula. -/
def outF (φ : Formula ℕ ℕ) (r : ℕ → ℕ) : Formula ℕ ℕ := number fnum id (phi3 (ren r φ))

/-! ### Tokens of the output -/

/-- The bits of `2n + b` are the bit `b` followed by the bits of `n`. -/
theorem bits_bit (b : Bool) (n : ℕ) (h : n = 0 → b = true) :
    Nat.bits (2 * n + b.toNat) = b :: Nat.bits n := by
  rw [← Nat.bits_append_bit n b h, Nat.bit_val]

/-- The digits of `8n + t` are the three bits of the tag `t` followed by those of `n`. -/
theorem digits_tag (n t : ℕ) (b₀ b₁ : Bool) (ht : t = b₀.toNat + 2 * b₁.toNat + 4) :
    digits (8 * n + t) = digit b₀ :: digit b₁ :: Token.one :: digits n := by
  have e1 : 8 * n + t = 2 * (4 * n + 2 + b₁.toNat) + b₀.toNat := by omega
  have e2 : 4 * n + 2 + b₁.toNat = 2 * (2 * n + 1) + b₁.toNat := by omega
  have e3 : 2 * n + 1 = 2 * n + true.toNat := rfl
  rw [digits, e1, bits_bit _ _ (by omega), e2, bits_bit _ _ (by omega), e3,
    bits_bit _ _ (fun _ => rfl)]
  rfl

/-- The tokens of `8n + 4` are `0`, `0`, `1` followed by those of `n`. -/
theorem numTokens_8_4 (n : ℕ) :
    numTokens (8 * n + 4) = Token.zero :: Token.zero :: Token.one :: numTokens n := by
  rw [numTokens_eq, numTokens_eq, digits_tag n 4 false false rfl]; rfl

/-- The tokens of `8n + 5` are `1`, `0`, `1` followed by those of `n`. -/
theorem numTokens_8_5 (n : ℕ) :
    numTokens (8 * n + 5) = Token.one :: Token.zero :: Token.one :: numTokens n := by
  rw [numTokens_eq, numTokens_eq, digits_tag n 5 true false rfl]; rfl

/-- The tokens of `8n + 6` are `0`, `1`, `1` followed by those of `n`. -/
theorem numTokens_8_6 (n : ℕ) :
    numTokens (8 * n + 6) = Token.zero :: Token.one :: Token.one :: numTokens n := by
  rw [numTokens_eq, numTokens_eq, digits_tag n 6 false true rfl]; rfl

/-- The names of Step 2 in the output: the shapes over `ℕ ⊕ Atom ℕ ℕ`. -/
abbrev Sh := Shape (ℕ ⊕ Atom ℕ ℕ)

/-- The tokens before the terms of a numbered atom of a shape. -/
def hdr : Sh → List Token
  | .eq => [Token.eq]
  | .ord o => ordTokens o
  | .rel P => Token.rel :: numTokens (fnum (.inl P))

/-- The tokens after the terms of a numbered atom of a shape. -/
def clo : Sh → List Token
  | .rel _ => [Token.stop]
  | _ => []

/-- Numbering a term with the identity numbering leaves it unchanged. -/
theorem numberTerm_id (t : Term ℕ) : numberTerm id t = t := by cases t <;> rfl

/-- The tokens of a numbered atom are its header, its two terms and its closing tokens. -/
theorem atomTokens_mk (sh : Sh) (s t : Term ℕ) :
    atomTokens (numberAtom fnum id ((sh.old ℕ).mk s t)) =
      hdr sh ++ termTokens s ++ termTokens t ++ clo sh := by
  cases sh <;> simp [Shape.old, Shape.mk, numberAtom, atomTokens, hdr, clo, numberTerm_id]

/-- The tokens of `P_c(u)`, from the tokens of the term `c`. -/
def markT (s : List Token) (u : Token) : List Token :=
  [Token.rel, Token.zero, Token.one, Token.one] ++ s.tail ++ [u, Token.stop]

/-- The tokens of the numbered formula `mark c u` are `markT` of the constant `c`. -/
theorem tokens_mark (c : ℕ) (u : Var) :
    tokens (number fnum id (mark (ν := ℕ ⊕ Atom ℕ ℕ) c u)) =
      markT (termTokens (.const c)) (varToken u) := by
  simp [mark, Formula.rel, number, numberAtom, tokens, atomTokens, fnum, numTokens_8_6, markT,
    termTokens, numberTerm]

/-- The kind of a term, from its tokens. -/
inductive TK
  | var
  | cst
  | other
  deriving DecidableEq

/-- The kinds of a first token form a finite type. -/
instance : Fintype TK := ⟨{.var, .cst, .other}, by intro x; cases x <;> simp⟩

/-- The kind of a term, from the first of its tokens. -/
def tkOf : Option Token → TK
  | some .x => .var
  | some .y => .var
  | some .const => .cst
  | _ => .other

/-- The kind of a term, from its tokens. -/
def tk (s : List Token) : TK := tkOf s.head?

/-- The variable other than the one of a token. -/
def othT : Option Token → Token
  | some .x => Token.y
  | _ => Token.x

/-- The kind of the tokens of a term is `var` for a variable and `cst` for a constant. -/
theorem tk_term (t : Term ℕ) :
    tk (termTokens t) = match t with | .var _ => .var | .const _ => .cst := by
  cases t with
  | var v => cases v <;> rfl
  | const c => rfl

/-- The other-variable token of the head of a variable term is that of the other variable. -/
theorem othT_var (v : Var) : othT (termTokens (Term.var v : Term ℕ)).head? = varToken (oth v) := by
  cases v <;> rfl

/-- Step 3 on the tokens of an atom with two terms: its header, terms and closer. -/
def elim2T (H s t C : List Token) : List Token :=
  match tk s, tk t with
  | .cst, .cst =>
      if s = t then
        [Token.ex, Token.x, Token.and] ++ markT s Token.x ++ H ++ [Token.x, Token.x] ++ C
      else [Token.ex, Token.x, Token.and] ++ markT s Token.x ++ [Token.ex, Token.y, Token.and] ++
        markT t Token.y ++ H ++ [Token.x, Token.y] ++ C
  | .cst, _ => [Token.ex, othT t.head?, Token.and] ++ markT s (othT t.head?) ++ H ++
      [othT t.head?] ++ t ++ C
  | _, .cst => [Token.ex, othT s.head?, Token.and] ++ markT t (othT s.head?) ++ H ++ s ++
      [othT s.head?] ++ C
  | _, _ => H ++ s ++ t ++ C

/-- Step 3 on the tokens of an atom with one term. -/
def elim1T (H s C : List Token) : List Token :=
  match tk s with
  | .cst => [Token.ex, Token.x, Token.and] ++ markT s Token.x ++ H ++ [Token.x] ++ C
  | _ => H ++ s ++ C

/-- The tokens of a term determine the term. -/
theorem termTokens_inj {s t : Term ℕ} (h : termTokens s = termTokens t) : s = t := by
  have := CodeFacts.termTokens_append_inj (r := []) (r' := []) (by simpa using h)
  exact this.1

/-- The tokens of the numbered formula `elim2 sh s t` are those given by `elim2T`. -/
theorem tokens_elim2 (sh : Sh) (s t : Term ℕ) :
    tokens (number fnum id (elim2 sh s t)) =
      elim2T (hdr sh) (termTokens s) (termTokens t) (clo sh) := by
  cases s with
  | var a =>
      cases t with
      | var b =>
          simp only [elim2, number, tokens, oldAtom_mk, atomTokens_mk, elim2T, tk_term]
      | const c =>
          simp only [elim2, number, tokens, oldAtom_mk, atomTokens_mk, elim2T, tk_term,
            othT_var, tokens_mark]
          simp [termTokens]
  | const c =>
      cases t with
      | var b =>
          simp only [elim2, number, tokens, oldAtom_mk, atomTokens_mk, elim2T, tk_term,
            othT_var, tokens_mark]
          simp [termTokens]
      | const d =>
          by_cases hcd : c = d
          · subst hcd
            simp only [elim2, if_true, number, tokens, oldAtom_mk, atomTokens_mk, elim2T,
              tk_term, tokens_mark]
            simp [termTokens, varToken]
          · have hne : termTokens (Term.const c : Term ℕ) ≠ termTokens (Term.const d) :=
              fun h => hcd (by simpa using termTokens_inj h)
            simp only [elim2, if_neg hcd, number, tokens, oldAtom_mk, atomTokens_mk, elim2T,
              tk_term, tokens_mark, if_neg hne]
            simp [termTokens, varToken]

/-- The tokens of the numbered formula `elim1 P t` are those given by `elim1T`. -/
theorem tokens_elim1 (P : ℕ ⊕ Atom ℕ ℕ) (t : Term ℕ) :
    tokens (number fnum id (elim1 P t)) =
      elim1T (Token.rel :: numTokens (fnum (.inl P))) (termTokens t) [Token.stop] := by
  cases t with
  | var a =>
      cases a <;> simp [elim1, number, tokens, oldAtom, numberAtom, atomTokens, elim1T, tk,
        tkOf, numberTerm, termTokens, varToken]
  | const c =>
      simp only [elim1, number, tokens, elim1T, tk_term, tokens_mark]
      simp [oldAtom, numberAtom, atomTokens, numberTerm, termTokens, varToken]

/-! ### Lists of words computed from the lexed tokens -/

/-- A word with no separator is its own single piece. -/
theorem splitOnP_single {Γ : Type} (p : Γ → Bool) (w : List Γ) (hw : ∀ x ∈ w, p x = false) :
    w.splitOnP p = [w] := by
  have h : w.any p = false := by simpa using hw
  rw [splitOnP_eq_cons, beforeSep_of_any_eq_false h, h]
  rfl

/-- The first letter is the token `const`. -/
def hConst : Option Sym → Bool
  | some (.inl .const) => true
  | _ => false

/-- The first letter is the token `rel`. -/
def hRel : Option Sym → Bool
  | some (.inl .rel) => true
  | _ => false

/-- A term as a piece. -/
def termW (t : Term ℕ) : List Sym := (termTokens t).map Sum.inl

/-- A piece that is a constant, followed by the separator `S`; nothing otherwise. -/
def cpieceK (v : List Sym) : List Sym :=
  if hConst v.head? then v ++ [Sum.inr Mk.S] else []

/-- The constants of an atom. -/
def constK (u : List Sym) : List Sym := (u.splitOnP isT).flatMap cpieceK

/-- The constants of a formula, from its tokens, each followed by `S`. -/
def constW (T : List Token) : List Sym := ((lex T).splitOnP isA).flatMap constK

/-- `constK` on the lexeme of an atom lists its constants as terms, each followed by `S`. -/
theorem constK_atomLex (a : Atom ℕ ℕ) :
    constK (atomLex a) = (a.terms.filterMap termConst).flatMap
      (fun c => termW (.const c) ++ [Sum.inr Mk.S]) := by
  rw [constK, atomLex_split]
  have hts : ∀ ts : List (Term ℕ), ((ts.map termTokens).map (List.map Sum.inl)).flatMap
      cpieceK = (ts.filterMap termConst).flatMap
        (fun c => termW (.const c) ++ [Sum.inr Mk.S]) := by
    intro ts
    induction ts with
    | nil => rfl
    | cons t ts ih =>
        rw [List.map_cons, List.map_cons, List.flatMap_cons, ih]
        cases t with
        | var v => cases v <;> simp [cpieceK, hConst, termTokens, varToken, termConst,
            List.filterMap_cons]
        | const c => simp [cpieceK, hConst, termTokens, termConst, termW]
  cases a with
  | eq s t =>
      have := hts [s, t]
      simp_all [atomPieces, Atom.terms, cpieceK, hConst]
  | ord o s t =>
      have := hts [s, t]
      cases o <;> simp_all [atomPieces, Atom.terms, cpieceK, hConst, ordTokens]
  | rel P ts =>
      have := hts ts
      simp_all [atomPieces, Atom.terms, cpieceK, hConst]

/-- `constW` on the tokens of a formula lists its constants as terms, each followed by `S`. -/
theorem constW_tokens (φ : Formula ℕ ℕ) :
    constW (tokens φ) = (constList φ).flatMap (fun c => termW (.const c) ++ [Sum.inr Mk.S]) := by
  rw [constW, pieces_lex constK (by simp [constK, cpieceK, hConst])]
  · simp only [constK_atomLex, constList, List.flatMap_assoc]
  · intro t _ ht
    rw [constK, splitOnP_single _ _ (by simp [isT])]
    cases t <;> simp_all [cpieceK, hConst]

/-- The lexer is computable in polynomial time. -/
theorem pt_lex : PolyTime lex := polyTime_transduce lstep lout (fun _ => []) LS.s0

/-- The function `cpieceK` is computable in polynomial time. -/
theorem pt_cpieceK : PolyTime cpieceK :=
  pt_if (fun v => hConst v.head?) (pt_head hConst polyTime_id)
    (polyTime_append_const polyTime_id _) (polyTime_const [])

/-- Mapping a polynomial-time function over the pieces of a word is in polynomial time. -/
theorem pt_split {Γ Δ : Type} [Fintype Γ] [Fintype Δ] (p : Γ → Bool) {f : List Γ → List Δ}
    (hf : PolyTime f) : PolyTime (fun w : List Γ => (w.splitOnP p).flatMap f) :=
  polyTime_of_eq (polyTime_flatMap_splitOnP p hf []) fun w => by simp

/-- The function `constK` is computable in polynomial time. -/
theorem pt_constK : PolyTime constK := pt_split isT pt_cpieceK

/-- The function `constW` is computable in polynomial time. -/
theorem pt_constW : PolyTime constW :=
  polyTime_comp (g := fun w : List Sym => (w.splitOnP isA).flatMap constK) pt_lex
    (pt_split isA pt_constK)

/-- The terms that substitutions take as values, each followed by `S`. -/
def termsW (T : List Token) : List Sym :=
  [Sum.inl Token.x, Sum.inr Mk.S, Sum.inl Token.y, Sum.inr Mk.S] ++ constW T

/-- `termsW` on the tokens of a formula lists its terms, each followed by `S`. -/
theorem termsW_tokens (φ : Formula ℕ ℕ) :
    termsW (tokens φ) = (termList φ).flatMap (fun t => termW t ++ [Sum.inr Mk.S]) := by
  simp [termsW, constW_tokens, termList, List.flatMap_map, termW, termTokens, varToken, Term.x,
    Term.y]

/-- The function `termsW` is computable in polynomial time. -/
theorem pt_termsW : PolyTime termsW := polyTime_const_append _ pt_constW

/-- No symbol of the word of a term is the marker `S`. -/
theorem isS_termW (t : Term ℕ) : ∀ x ∈ termW t, isS x = false := by
  intro x hx
  obtain ⟨a, _, rfl⟩ := List.mem_map.1 hx
  rfl

/-- No symbol of the word of a term is the marker `E`. -/
theorem isE_termW (t : Term ℕ) : ∀ x ∈ termW t, isE x = false := by
  intro x hx
  obtain ⟨a, _, rfl⟩ := List.mem_map.1 hx
  rfl

/-- The word of a term has a first symbol. -/
theorem termW_ne (t : Term ℕ) : (termW t).head?.isSome = true := by
  cases t with
  | var v => cases v <;> rfl
  | const c => rfl

/-- The word of a term is not empty. -/
theorem termW_ne' (t : Term ℕ) : termW t ≠ [] := by
  cases t with
  | var v => cases v <;> simp [termW, termTokens]
  | const c => simp [termW, termTokens]

/-- The word `termsW` of a formula splits at `S` into the words of its terms. -/
theorem termsW_split (φ : Formula ℕ ℕ) :
    (termsW (tokens φ)).splitOnP isS = (termList φ).map termW ++ [[]] := by
  rw [termsW_tokens]
  exact split_sep isS _ rfl termW _ (fun t _ => isS_termW t)

/-- A substitution as a piece: its two values, separated by `E`. -/
def pairW (p : Term ℕ × Term ℕ) : List Sym := termW p.1 ++ [Sum.inr Mk.E] ++ termW p.2

/-- Two non-empty pieces as a pair, followed by `S`. -/
def pairK (u v : List Sym) : List Sym :=
  if u.head?.isSome then (if v.head?.isSome then u ++ [Sum.inr Mk.E] ++ v ++ [Sum.inr Mk.S]
    else []) else []

/-- All substitutions, from the tokens. -/
def subsW (T : List Token) : List Sym :=
  ((termsW T).splitOnP isS).flatMap (fun u => ((termsW T).splitOnP isS).flatMap
    (fun v => pairK u v))

/-- `subsW` on the tokens of a formula lists the pairs of its terms, each followed by `S`. -/
theorem subsW_tokens (φ : Formula ℕ ℕ) :
    subsW (tokens φ) = (subsList φ).flatMap (fun p => pairW p ++ [Sum.inr Mk.S]) := by
  rw [subsW, termsW_split]
  simp [pairK, subsList, List.flatMap_map, pairW, List.flatMap_assoc, termW_ne']

/-- The function `subsW` is computable in polynomial time. -/
theorem pt_subsW : PolyTime subsW := by
  have hK : PolyTime (fun z : List (Sym ⊕ Sym) => pairK (lefts z) (rights z)) :=
    pt_if (fun z => (lefts z).head?.isSome) (pt_head _ polyTime_lefts)
      (pt_if (fun z => (rights z).head?.isSome) (pt_head _ polyTime_rights)
        (polyTime_append_const (polyTime_append (polyTime_append_const polyTime_lefts _)
          polyTime_rights) _) (polyTime_const []))
      (polyTime_const [])
  exact pt_loop2 isS isS hK pt_termsW pt_termsW

/-- No symbol of the word of a pair of terms is the marker `S`. -/
theorem isS_pairW (p : Term ℕ × Term ℕ) : ∀ x ∈ pairW p, isS x = false := by
  intro x hx
  simp only [pairW, List.mem_append, List.mem_singleton] at hx
  rcases hx with (h | rfl) | h
  · exact isS_termW _ x h
  · rfl
  · exact isS_termW _ x h

/-- The word `subsW` of a formula splits at `S` into the words of its pairs of terms. -/
theorem subsW_split (φ : Formula ℕ ℕ) :
    (subsW (tokens φ)).splitOnP isS = (subsList φ).map pairW ++ [[]] := by
  rw [subsW_tokens]
  exact split_sep isS _ rfl pairW _ (fun p _ => isS_pairW p)

/-- The word of a pair of terms has a first symbol. -/
theorem pairW_ne (p : Term ℕ × Term ℕ) : (pairW p).head?.isSome = true := by
  obtain ⟨s, t⟩ := p
  cases s with
  | var v => cases v <;> rfl
  | const c => rfl

/-- The part of the word of a pair of terms before `E` is the word of its first term. -/
theorem beforeSep_pairW (p : Term ℕ × Term ℕ) : beforeSep isE (pairW p) = termW p.1 := by
  rw [pairW, List.append_assoc, List.singleton_append]
  exact beforeSep_append_cons _ (isE_termW _) rfl

/-- The part of the word of a pair of terms after `E` is the word of its second term. -/
theorem afterSep_pairW (p : Term ℕ × Term ℕ) : afterSep isE (pairW p) = termW p.2 := by
  rw [pairW, List.append_assoc, List.singleton_append]
  exact afterSep_append_cons _ (isE_termW _) rfl

/-- The pieces of an atom, counted by the markers `T`. -/
theorem cntT_atomLex (a : Atom ℕ ℕ) : ((atomLex a).filter isT).length = (atomPieces a).length := by
  have : ∀ L : List (List Token), ((withMk .T L).filter isT).length = L.length := by
    intro L
    induction L with
    | nil => rfl
    | cons p L ih =>
        simp only [withMk, List.flatMap_cons, List.filter_append, List.length_append] at ih ⊢
        rw [ih]
        have : (p.map (Sum.inl : Token → Sym)).filter isT = [] := by
          rw [List.filter_eq_nil_iff]
          intro x hx
          obtain ⟨t, _, rfl⟩ := List.mem_map.1 hx
          simp [isT]
        have h2 : List.filter isT [(Sum.inr Mk.T : Sym)] = [Sum.inr Mk.T] := rfl
        rw [this, h2]
        simp only [List.length_nil, List.length_cons]
        omega
  exact this _

/-- An atom of `Γ`, from its lexeme, followed by `S`; nothing otherwise. -/
def gammaK (u : List Sym) : List Sym :=
  if hRel u.head? then
    (if decide ((u.filter isT).length = 2) then (lefts u).map Sum.inl ++ [Sum.inr Mk.S]
    else if decide (5 ≤ (u.filter isT).length) then (lefts u).map Sum.inl ++ [Sum.inr Mk.S]
    else [])
  else []

/-- The atoms of `Γ`, from the tokens. -/
def gammaW (T : List Token) : List Sym := ((lex T).splitOnP isA).flatMap gammaK

/-- `gammaK` keeps the tokens of an atom of `Γ` and drops every other atom. -/
theorem gammaK_atomLex (a : Atom ℕ ℕ) :
    gammaK (atomLex a) =
      if isGammaAtom a then (atomTokens a).map Sum.inl ++ [Sum.inr Mk.S] else [] := by
  rw [gammaK, cntT_atomLex, lefts_atomLex]
  cases a with
  | eq s t => simp [atomLex, withMk, atomPieces, hRel, isGammaAtom]
  | ord o s t => cases o <;> simp [atomLex, withMk, atomPieces, hRel, isGammaAtom, ordTokens]
  | rel P ts =>
      have hh : hRel (atomLex (.rel P ts)).head? = true := by
        simp [atomLex, withMk, atomPieces, hRel]
      rw [hh]
      simp only [atomPieces, List.length_cons, List.length_append, List.length_map,
        isGammaAtom, if_true]
      by_cases h0 : ts.length = 0
      · simp [h0]
      · by_cases h3 : 3 ≤ ts.length
        · simp [h0, h3, show ¬ ts.length + 1 + 1 = 2 by omega,
            show 5 ≤ ts.length + 1 + 1 by omega]
        · simp [h0, h3, show ¬ ts.length + 1 + 1 = 2 by omega,
            show ¬ 5 ≤ ts.length + 1 + 1 by omega]

/-- Mapping a list with a conditional piece is mapping its filtered sublist. -/
theorem flatMap_ite_filter {α β : Type} (p : α → Bool) (F : α → List β) (L : List α) :
    L.flatMap (fun a => if p a then F a else []) = (L.filter p).flatMap F := by
  induction L with
  | nil => rfl
  | cons a L ih => cases h : p a <;> simp [h, ih]

/-- `gammaW` on the tokens of a formula lists the atoms of `Γ`, each followed by `S`. -/
theorem gammaW_tokens (φ : Formula ℕ ℕ) :
    gammaW (tokens φ) = (gammaList φ).flatMap (fun γ => (atomTokens γ).map Sum.inl ++
      [Sum.inr Mk.S]) := by
  rw [gammaW, pieces_lex gammaK (by simp [gammaK, hRel])]
  · simp only [gammaK_atomLex, gammaList]
    exact flatMap_ite_filter _ _ _
  · intro t ht _
    cases t <;> simp_all [gammaK, hRel, isAtomStart]

/-- The function `gammaK` is computable in polynomial time. -/
theorem pt_gammaK : PolyTime gammaK := by
  have hF : PolyTime (fun u : List Sym => (lefts u).map Sum.inl ++ [(Sum.inr Mk.S : Sym)]) :=
    polyTime_append_const (polyTime_comp polyTime_lefts (polyTime_map _)) _
  have h2 : PolyTime (fun u : List Sym => [decide ((u.filter isT).length = 2)]) :=
    polyTime_of_eq (polyTime_decide_length_eq (polyTime_filter isT)
      (polyTime_const [(), ()])) fun u => by simp
  have h5 : PolyTime (fun u : List Sym => [decide (5 ≤ (u.filter isT).length)]) :=
    polyTime_of_eq (polyTime_decide_length_le (polyTime_const [(), (), (), (), ()])
      (polyTime_filter isT)) fun u => by simp
  exact pt_if (fun u => hRel u.head?) (pt_head hRel polyTime_id)
    (pt_if _ h2 hF (pt_if _ h5 hF (polyTime_const []))) (polyTime_const [])

/-- The function `gammaW` is computable in polynomial time. -/
theorem pt_gammaW : PolyTime gammaW :=
  polyTime_comp (g := fun w : List Sym => (w.splitOnP isA).flatMap gammaK) pt_lex
    (pt_split isA pt_gammaK)

/-- A substitution on the tokens of a variable. -/
def substTok (ρ : Var → Term ℕ) (a : Token) : List Token :=
  if a = Token.x then termTokens (ρ .x) else if a = Token.y then termTokens (ρ .y) else [a]

/-- A substitution of the tokens of a number leaves them unchanged. -/
theorem numTokens_subst (ρ : Var → Term ℕ) (n : ℕ) :
    (numTokens n).flatMap (substTok ρ) = numTokens n := by
  rw [numTokens_eq, digits]
  simp only [List.flatMap_append, List.flatMap_map]
  have : ∀ l : List Bool, l.flatMap (fun b => substTok ρ (digit b)) = l.map digit := by
    intro l
    induction l with
    | nil => rfl
    | cons b l ih =>
        rw [List.flatMap_cons, List.map_cons, ih]
        cases b <;> simp [substTok, digit]
  rw [this]
  simp [substTok]

/-- Substituting in the tokens of a term gives the tokens of the substituted term. -/
theorem termTokens_subst (ρ : Var → Term ℕ) (t : Term ℕ) :
    (termTokens t).flatMap (substTok ρ) = termTokens (substTerm ρ t) := by
  cases t with
  | var v => cases v <;> simp [termTokens, varToken, substTok, substTerm]
  | const c =>
      simp only [termTokens, List.flatMap_cons, numTokens_subst, substTerm]
      simp [substTok]

/-- Substituting in the tokens of an atom gives the tokens of the substituted atom. -/
theorem atomTokens_subst (ρ : Var → Term ℕ) (γ : Atom ℕ ℕ) :
    (atomTokens γ).flatMap (substTok ρ) = atomTokens (substAtom ρ γ) := by
  cases γ with
  | eq s t =>
      simp only [atomTokens, substAtom, List.flatMap_cons, List.flatMap_append,
        termTokens_subst]
      simp [substTok]
  | ord o s t =>
      cases o <;> simp only [atomTokens, substAtom, ordTokens, List.flatMap_cons,
        List.flatMap_append, termTokens_subst, numTokens_subst, List.cons_append] <;>
        simp [substTok]
  | rel P ts =>
      simp only [atomTokens, substAtom, List.flatMap_cons, List.flatMap_append,
        numTokens_subst, List.flatMap_assoc, termTokens_subst, List.flatMap_map]
      simp [substTok]

/-- A substitution, given as a piece, on the letters of an atom. -/
def substW (u v : List Sym) : List Sym :=
  u.flatMap (fun a => if a = Sum.inl Token.x then beforeSep isE v
    else if a = Sum.inl Token.y then afterSep isE v else [a])

/-- `substW` of the tokens of an atom and a pair writes the substituted atom. -/
theorem substW_map (l : List Token) (p : Term ℕ × Term ℕ) :
    substW (l.map Sum.inl) (pairW p) = (l.flatMap (substTok (substOf p.1 p.2))).map Sum.inl := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      simp only [substW, List.map_cons, List.flatMap_cons] at ih ⊢
      rw [ih, List.map_append]
      congr 1
      cases a <;> simp [substTok, beforeSep_pairW, afterSep_pairW, termW, substOf]

/-- An atom of `Γ⁺` from an atom of `Γ` and a substitution, followed by `S`. -/
def g1K (u v : List Sym) : List Sym :=
  if u.head?.isSome then (if v.head?.isSome then substW u v ++ [Sum.inr Mk.S] else []) else []

/-- The atoms of `Γ⁺`, from the tokens. -/
def g1W (T : List Token) : List Sym :=
  ((gammaW T).splitOnP isS).flatMap (fun u => ((subsW T).splitOnP isS).flatMap
    (fun v => g1K u v))

/-- The tokens of an atom are not empty. -/
theorem atomTokens_ne (γ : Atom ℕ ℕ) : atomTokens γ ≠ [] := by
  cases γ with
  | eq => simp [atomTokens]
  | ord o => cases o <;> simp [atomTokens, ordTokens]
  | rel => simp [atomTokens]

/-- No symbol of the word of the tokens of an atom is the marker `S`. -/
theorem isS_atomW (γ : Atom ℕ ℕ) : ∀ x ∈ (atomTokens γ).map (Sum.inl : Token → Sym),
    isS x = false := by
  intro x hx
  obtain ⟨a, _, rfl⟩ := List.mem_map.1 hx
  rfl

/-- `g1W` on the tokens of a formula lists the atoms of `Γ⁺`, each followed by `S`. -/
theorem g1W_tokens (φ : Formula ℕ ℕ) :
    g1W (tokens φ) = (g1List φ).flatMap (fun γ => (atomTokens γ).map Sum.inl ++
      [Sum.inr Mk.S]) := by
  rw [g1W, gammaW_tokens, subsW_split,
    split_sep isS _ rfl (fun γ => (atomTokens γ).map Sum.inl) _ (fun γ _ => isS_atomW γ)]
  simp only [List.flatMap_append, List.flatMap_map, g1List, List.flatMap_assoc]
  simp [g1K, pairW_ne, substW_map, atomTokens_subst, atomTokens_ne]

/-- Substitution on words, as a function of the two parts, is computable in polynomial time. -/
theorem pt_substW : PolyTime (fun z : List (Sym ⊕ Sym) => substW (lefts z) (rights z)) := by
  refine polyTime_flatMap_of_polyTime (h := fun a v => if a = Sum.inl Token.x then
    beforeSep isE v else if a = Sum.inl Token.y then afterSep isE v else [a]) (fun a => ?_)
    polyTime_lefts polyTime_rights
  by_cases hx : a = Sum.inl Token.x
  · exact polyTime_of_eq (polyTime_beforeSep isE) fun v => by simp [hx]
  · by_cases hy : a = Sum.inl Token.y
    · exact polyTime_of_eq (polyTime_afterSep isE) fun v => by simp [hy]
    · exact polyTime_of_eq (polyTime_const [a]) fun v => by simp [hx, hy]

/-- The function `g1W` is computable in polynomial time. -/
theorem pt_g1W : PolyTime g1W := by
  have hK : PolyTime (fun z : List (Sym ⊕ Sym) => g1K (lefts z) (rights z)) :=
    pt_if (fun z => (lefts z).head?.isSome) (pt_head _ polyTime_lefts)
      (pt_if (fun z => (rights z).head?.isSome) (pt_head _ polyTime_rights)
        (polyTime_append_const pt_substW _) (polyTime_const []))
      (polyTime_const [])
  exact pt_loop2 isS isS hK pt_gammaW pt_subsW

/-! ### Step 3 on tokens, in polynomial time -/

/-- The tokens of `P_γ` before its terms, from the tokens of `γ`. -/
def freshHdr (l : List Token) : List Token :=
  [Token.rel, Token.one, Token.zero, Token.one] ++ (l.flatMap Token.bits).map digit ++
    [Token.one, Token.stop]

/-- The header of the name of a fresh atom is `freshHdr` of the tokens of the atom. -/
theorem hdr_fresh (γ : Atom ℕ ℕ) :
    hdr (Shape.rel (Sum.inr γ)) = freshHdr (atomTokens γ) := by
  simp only [hdr, fnum, numTokens_8_5, numTokens_eq, digits, atomNum, bits_binValue_append_true,
    freshHdr]
  simp [digit]

/-- The tokens of an old name before its terms, from the tokens of the input. -/
def relHdr (h : List Token) : List Token := [Token.rel, Token.zero, Token.zero, Token.one] ++ h.tail

/-- The header of an old name is `relHdr` of its relation tokens. -/
theorem hdr_old (P : ℕ) : hdr (Shape.rel (Sum.inl P)) = relHdr (Token.rel :: numTokens P) := by
  simp [hdr, fnum, numTokens_8_4, relHdr]

/-- The tokens of the numbered elimination of a fresh atom are given by `elim2T`. -/
theorem tokens_fresh (γ : Atom ℕ ℕ) (s t : Term ℕ) :
    tokens (number fnum id (mapAtoms elimAtomFn (fresh γ s t))) =
      elim2T (freshHdr (atomTokens γ)) (termTokens s) (termTokens t) [Token.stop] := by
  have h := tokens_elim2 (Shape.rel (Sum.inr γ)) s t
  rw [hdr_fresh] at h
  simpa [fresh, Formula.rel, mapAtoms, elimAtomFn, clo] using h

/-- The branches of `elim2T`. -/
def elim2Ti (i j : TK) (H s t C : List Token) : List Token :=
  match i, j with
  | .cst, .cst =>
      if s = t then
        [Token.ex, Token.x, Token.and] ++ markT s Token.x ++ H ++ [Token.x, Token.x] ++ C
      else [Token.ex, Token.x, Token.and] ++ markT s Token.x ++ [Token.ex, Token.y, Token.and] ++
        markT t Token.y ++ H ++ [Token.x, Token.y] ++ C
  | .cst, _ => [Token.ex, othT t.head?, Token.and] ++ markT s (othT t.head?) ++ H ++
      [othT t.head?] ++ t ++ C
  | _, .cst => [Token.ex, othT s.head?, Token.and] ++ markT t (othT s.head?) ++ H ++ s ++
      [othT s.head?] ++ C
  | _, _ => H ++ s ++ t ++ C

/-- The function `elim2T` is `elim2Ti` at the kinds of the first tokens of the terms. -/
theorem elim2T_eq (H s t C : List Token) : elim2T H s t C = elim2Ti (tk s) (tk t) H s t C := by
  unfold elim2T elim2Ti
  rcases tk s with _ | _ | _ <;> rcases tk t with _ | _ | _ <;> rfl

/-- Testing the kind of a computed token word against a fixed kind is in polynomial time. -/
theorem pt_tk {Ω : Type} {s : List Ω → List Token} (hs : PolyTime s) (i : TK) :
    PolyTime (fun w => [decide (tk (s w) = i)]) :=
  pt_head (fun o => decide (tkOf o = i)) hs

/-- Writing a mark of a computed word before a computed word is in polynomial time. -/
theorem pt_markT {Ω : Type} [Fintype Ω] {s : List Ω → List Token} (hs : PolyTime s)
    {u : List Ω → List Token} (hu : PolyTime u) :
    PolyTime (fun w => [Token.rel, Token.zero, Token.one, Token.one] ++ (s w).tail ++ u w) :=
  polyTime_append (polyTime_const_append _ (polyTime_comp hs polyTime_tail)) hu

/-- Writing a mark of a computed word with a computed other-variable is in polynomial time. -/
theorem pt_markT' {Ω : Type} [Fintype Ω] {s : List Ω → List Token} (hs : PolyTime s)
    {u : List Ω → List Token} (hu : PolyTime u) :
    PolyTime (fun w => [Token.rel, Token.zero, Token.one, Token.one] ++ (s w).tail ++
      [othT (u w).head?, Token.stop]) :=
  pt_markT hs (polyTime_comp hu (polyTime_ofHead (fun o => [othT o, Token.stop])))

/-- The function `elim2T` on computed arguments is computable in polynomial time. -/
theorem pt_elim2T {Ω : Type} [Fintype Ω] {H s t : List Ω → List Token} (hH : PolyTime H)
    (hs : PolyTime s) (ht : PolyTime t) (C : List Token) :
    PolyTime (fun w => elim2T (H w) (s w) (t w) C) := by
  have hoth : ∀ {f : List Ω → List Token}, PolyTime f →
      PolyTime (fun w => [othT (f w).head?]) :=
    fun hf => polyTime_comp hf (polyTime_ofHead (fun o => [othT o]))
  have hb : ∀ i j, PolyTime (fun w => elim2Ti i j (H w) (s w) (t w) C) := by
    intro i j
    have h1 : PolyTime (fun w => [Token.ex, othT (t w).head?, Token.and] ++
        markT (s w) (othT (t w).head?) ++ H w ++ [othT (t w).head?] ++ t w ++ C) := by
      refine polyTime_of_eq (polyTime_append_const (polyTime_append (polyTime_append
        (polyTime_append (polyTime_append (polyTime_const_append [Token.ex]
          (polyTime_append_const (hoth ht) [Token.and])) (pt_markT' hs ht)) hH) (hoth ht)) ht)
          C) fun w => ?_
      simp [markT]
    have h2 : PolyTime (fun w => [Token.ex, othT (s w).head?, Token.and] ++
        markT (t w) (othT (s w).head?) ++ H w ++ s w ++ [othT (s w).head?] ++ C) := by
      refine polyTime_of_eq (polyTime_append_const (polyTime_append (polyTime_append
        (polyTime_append (polyTime_append (polyTime_const_append [Token.ex]
          (polyTime_append_const (hoth hs) [Token.and])) (pt_markT' ht hs)) hH) hs) (hoth hs))
          C) fun w => ?_
      simp [markT]
    have h3 : PolyTime (fun w => H w ++ s w ++ t w ++ C) :=
      polyTime_append_const (polyTime_append (polyTime_append hH hs) ht) _
    have hx : PolyTime (fun w => [Token.ex, Token.x, Token.and] ++ markT (s w) Token.x ++ H w ++
        [Token.x, Token.x] ++ C) := by
      simp only [markT]
      exact polyTime_append_const (polyTime_append_const (polyTime_append (polyTime_const_append _
        (polyTime_append_const (polyTime_const_append _ (polyTime_comp hs polyTime_tail)) _))
        hH) _) _
    have hy : PolyTime (fun w => [Token.ex, Token.x, Token.and] ++ markT (s w) Token.x ++
        [Token.ex, Token.y, Token.and] ++ markT (t w) Token.y ++ H w ++ [Token.x, Token.y] ++
        C) := by
      simp only [markT]
      exact polyTime_append_const (polyTime_append_const (polyTime_append (polyTime_append
        (polyTime_append_const (polyTime_const_append _ (polyTime_append_const
          (polyTime_const_append _ (polyTime_comp hs polyTime_tail)) _)) _)
        (polyTime_append_const (polyTime_const_append _ (polyTime_comp ht polyTime_tail)) _))
        hH) _) _
    have hc : PolyTime (fun w => elim2Ti .cst .cst (H w) (s w) (t w) C) :=
      polyTime_of_eq (pt_if (fun w => decide (s w = t w)) (polyTime_decide_eq hs ht) hx hy)
        fun w => by by_cases h : s w = t w <;> simp [elim2Ti, h]
    cases i <;> cases j
    all_goals first
      | exact hc
      | exact polyTime_of_eq h1 fun w => rfl
      | exact polyTime_of_eq h2 fun w => rfl
      | exact polyTime_of_eq h3 fun w => rfl
  have hsel : ∀ i, PolyTime (fun w => [decide (tk (s w) = i)]) := pt_tk hs
  refine polyTime_of_eq (polyTime_cases (fun w => tk (s w)) hsel
    (fun i w => elim2Ti i (tk (t w)) (H w) (s w) (t w) C)
    (fun i => polyTime_cases (fun w => tk (t w)) (pt_tk ht)
      (fun j w => elim2Ti i j (H w) (s w) (t w) C) (fun j => hb i j))) fun w => ?_
  simp [elim2T_eq]

/-- The function `elim1T` on computed arguments is computable in polynomial time. -/
theorem pt_elim1T {Ω : Type} [Fintype Ω] {H s : List Ω → List Token} (hH : PolyTime H)
    (hs : PolyTime s) (C : List Token) : PolyTime (fun w => elim1T (H w) (s w) C) := by
  have hx : PolyTime (fun w => [Token.ex, Token.x, Token.and] ++ markT (s w) Token.x ++ H w ++
      [Token.x] ++ C) := by
    simp only [markT]
    exact polyTime_append_const (polyTime_append_const (polyTime_append (polyTime_const_append _
      (polyTime_append_const (polyTime_const_append _ (polyTime_comp hs polyTime_tail)) _))
      hH) _) _
  have h3 : PolyTime (fun w => H w ++ s w ++ C) := polyTime_append_const (polyTime_append hH hs) _
  refine polyTime_of_eq (pt_if (fun w => decide (tk (s w) = .cst)) (pt_tk hs .cst) hx h3)
    fun w => ?_
  unfold elim1T
  cases tk (s w) <;> simp

/-- The function `freshHdr` on a computed word is computable in polynomial time. -/
theorem pt_freshHdr {Ω : Type} {f : List Ω → List Token} (hf : PolyTime f) :
    PolyTime (fun w => freshHdr (f w)) :=
  polyTime_append_const (polyTime_const_append _ (polyTime_comp (polyTime_comp hf
    (polyTime_flatMap Token.bits)) (polyTime_map digit))) _

/-! ### The sentences `(♥)` on tokens -/

/-- The tokens of `(♥)` after Step 3, from an atom of `Γ⁺` and a substitution as pieces. -/
def heartW (u v : List Sym) : List Token :=
  [Token.all, Token.x, Token.all, Token.y, Token.and, Token.or, Token.neg] ++
    (freshHdr (lefts (substW u v)) ++ [Token.x, Token.y, Token.stop]) ++
    elim2T (freshHdr (lefts u)) (lefts (beforeSep isE v)) (lefts (afterSep isE v)) [Token.stop] ++
    [Token.or, Token.neg] ++
    elim2T (freshHdr (lefts u)) (lefts (beforeSep isE v)) (lefts (afterSep isE v)) [Token.stop] ++
    (freshHdr (lefts (substW u v)) ++ [Token.x, Token.y, Token.stop])

/-- A conjunct `(♥)`, after Step 3, from two non-empty pieces, written out by `wr`. -/
def heartK {Δ : Type} (wr : List Token → List Δ) (u v : List Sym) : List Δ :=
  if u.head?.isSome then (if v.head?.isSome then wr (heartW u v) else []) else []

/-- The conjuncts `(♥)` after Step 3, from the tokens, each written out by `wr`. -/
def heartsWith {Δ : Type} (wr : List Token → List Δ) (T : List Token) : List Δ :=
  ((g1W T).splitOnP isS).flatMap (fun u => ((subsW T).splitOnP isS).flatMap
    (fun v => heartK wr u v))

/-- The conjuncts `(♥)` after Step 3, from the tokens, each after the token `and`. -/
def heartsW (T : List Token) : List Token := heartsWith (Token.and :: ·) T

/-- The tokens of the numbered sentence `(♥)` are those written by `heartW`. -/
theorem tokens_heart (γ : Atom ℕ ℕ) (p : Term ℕ × Term ℕ) :
    tokens (number fnum id (elimF (heart γ (substOf p.1 p.2)))) =
      heartW ((atomTokens γ).map Sum.inl) (pairW p) := by
  have hA := tokens_fresh (substAtom (substOf p.1 p.2) γ) Term.x Term.y
  have hB := tokens_fresh γ p.1 p.2
  simp only [heart, Formula.iff, Formula.imp, elimF, mapAtoms, number, tokens, substOf]
  rw [hA, hB]
  simp only [heartW, substW_map, lefts_map_inl, atomTokens_subst, beforeSep_pairW,
    afterSep_pairW, termW]
  simp [elim2T, tk, tkOf, Term.x, Term.y, termTokens, varToken]

/-- The word `g1W` of a formula splits at `S` into the words of the atoms of `Γ⁺`. -/
theorem g1W_split (φ : Formula ℕ ℕ) :
    (g1W (tokens φ)).splitOnP isS = (g1List φ).map (fun γ => (atomTokens γ).map Sum.inl) ++
      [[]] := by
  rw [g1W_tokens]
  exact split_sep isS _ rfl _ _ (fun γ _ => isS_atomW γ)

/-- The conjuncts `(♥)` after Step 3 on the tokens of a formula, each written out by `wr`. -/
theorem heartsWith_tokens {Δ : Type} (wr : List Token → List Δ) (φ : Formula ℕ ℕ) :
    heartsWith wr (tokens φ) = (heartList φ).flatMap
      (fun σ => wr (tokens (number fnum id (elimF σ)))) := by
  rw [heartsWith, g1W_split, subsW_split]
  simp only [List.flatMap_append, List.flatMap_map, heartList, List.flatMap_assoc, tokens_heart]
  simp [heartK, pairW_ne, atomTokens_ne]

/-- The conjuncts `(♥)` after Step 3 on the tokens of a formula. -/
theorem heartsW_tokens (φ : Formula ℕ ℕ) :
    heartsW (tokens φ) = (heartList φ).flatMap
      (fun σ => Token.and :: tokens (number fnum id (elimF σ))) :=
  heartsWith_tokens _ φ

/-- The function `heartW`, on the two parts of a sum word, is computable in polynomial time. -/
theorem pt_heartW : PolyTime (fun z : List (Sym ⊕ Sym) => heartW (lefts z) (rights z)) := by
  have hA : PolyTime (fun z : List (Sym ⊕ Sym) =>
      freshHdr (lefts (substW (lefts z) (rights z))) ++ [Token.x, Token.y, Token.stop]) :=
    polyTime_append_const (pt_freshHdr (polyTime_comp pt_substW polyTime_lefts)) _
  have hB : PolyTime (fun z : List (Sym ⊕ Sym) =>
      elim2T (freshHdr (lefts (lefts z))) (lefts (beforeSep isE (rights z)))
        (lefts (afterSep isE (rights z))) [Token.stop]) :=
    pt_elim2T (pt_freshHdr (polyTime_comp polyTime_lefts polyTime_lefts))
      (polyTime_comp (polyTime_comp polyTime_rights (polyTime_beforeSep isE)) polyTime_lefts)
      (polyTime_comp (polyTime_comp polyTime_rights (polyTime_afterSep isE)) polyTime_lefts) _
  exact polyTime_append (polyTime_append_const (polyTime_append (polyTime_const_append _ hA) hB)
    _ |> fun h => polyTime_append h hB) hA

/-- The conjuncts `(♥)`, written out by a polynomial-time `wr`, in polynomial time. -/
theorem pt_heartsWith {Δ : Type} [Fintype Δ] {wr : List Token → List Δ} (hwr : PolyTime wr) :
    PolyTime (heartsWith wr) := by
  have hK : PolyTime (fun z : List (Sym ⊕ Sym) => heartK wr (lefts z) (rights z)) :=
    pt_if (fun z => (lefts z).head?.isSome) (pt_head _ polyTime_lefts)
      (pt_if (fun z => (rights z).head?.isSome) (pt_head _ polyTime_rights)
        (polyTime_comp pt_heartW hwr) (polyTime_const []))
      (polyTime_const [])
  exact pt_loop2 isS isS hK pt_g1W pt_subsW

/-- The conjuncts `(♥)` in polynomial time. -/
theorem pt_heartsW : PolyTime heartsW := pt_heartsWith (polyTime_cons _ polyTime_id)

/-! ### The conjuncts added by Step 3 on tokens -/

/-- The tokens of `∃x P_c(x)`. -/
def someT (s : List Token) : List Token := [Token.ex, Token.x] ++ markT s Token.x

/-- The tokens of `∀x∀y (P_c(x) ∧ P_c(y) → x = y)`. -/
def oneT (s : List Token) : List Token :=
  [Token.all, Token.x, Token.all, Token.y, Token.or, Token.neg, Token.and] ++ markT s Token.x ++
    markT s Token.y ++ [Token.eq, Token.x, Token.y]

/-- The tokens of `∀x ¬(P_c(x) ∧ P_d(x))`. -/
def apartT (s t : List Token) : List Token :=
  [Token.all, Token.x, Token.neg, Token.and] ++ markT s Token.x ++ markT t Token.x

/-- The first two added conjuncts of a constant, each written out by `wr`. -/
def someOneK {Δ : Type} (wr : List Token → List Δ) (u : List Sym) : List Δ :=
  if u.head?.isSome then wr (someT (lefts u)) ++ wr (oneT (lefts u)) else []

/-- The added conjunct of two distinct constants, written out by `wr`. -/
def apartK {Δ : Type} (wr : List Token → List Δ) (u v : List Sym) : List Δ :=
  if u.head?.isSome then (if v.head?.isSome then
    (if decide (u = v) then [] else wr (apartT (lefts u) (lefts v))) else []) else []

/-- The conjuncts added by Step 3, from the tokens, each written out by `wr`. -/
def addedWith {Δ : Type} (wr : List Token → List Δ) (T : List Token) : List Δ :=
  ((constW T).splitOnP isS).flatMap (someOneK wr) ++
    ((constW T).splitOnP isS).flatMap (fun u => ((constW T).splitOnP isS).flatMap
      (fun v => apartK wr u v))

/-- The conjuncts added by Step 3, from the tokens, each after the token `and`. -/
def addedW (T : List Token) : List Token := addedWith (Token.and :: ·) T

/-- The word `constW` of a formula splits at `S` into the words of its constants. -/
theorem constW_split (φ : Formula ℕ ℕ) :
    (constW (tokens φ)).splitOnP isS = (constList φ).map (fun c => termW (.const c)) ++ [[]] := by
  rw [constW_tokens]
  exact split_sep isS _ rfl (fun c => termW (.const c)) _ (fun c _ => isS_termW _)

/-- The words of two constant terms are equal only for equal constants. -/
theorem termW_inj (c d : ℕ) (h : termW (.const c) = termW (.const d)) : c = d := by
  have h1 : termTokens (.const c) = termTokens (.const d) :=
    List.map_injective_iff.2 Sum.inl_injective h
  simpa using termTokens_inj h1

/-- The conjuncts added by Step 3 on the tokens of a formula, each written out by `wr`. -/
theorem addedWith_tokens {Δ : Type} (wr : List Token → List Δ) (φ : Formula ℕ ℕ) :
    addedWith wr (tokens φ) = (addedList (μ := ℕ ⊕ Atom ℕ ℕ) (constList φ)).flatMap
      (fun σ => wr (tokens (number fnum id σ))) := by
  rw [addedWith, constW_split]
  have hm : ∀ c u, tokens (number fnum id (mark (ν := ℕ ⊕ Atom ℕ ℕ) c u)) =
      markT (termTokens (.const c)) (varToken u) := tokens_mark
  simp only [List.flatMap_append, List.flatMap_map, addedList, List.flatMap_assoc]
  congr 1
  · simp [someOneK, someMark, oneMark, number, tokens, hm, someT, oneT, termW,
      Formula.imp, Formula.eq, numberAtom, atomTokens, numberTerm, termTokens, varToken, Term.x,
      Term.y]
  · have e1 : ∀ u, apartK wr u [] = [] := fun u => by simp [apartK]
    have e2 : ∀ v, apartK wr [] v = [] := fun v => by simp [apartK]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, e1, e2]
    have e3 : ∀ L : List ℕ, L.flatMap (fun _ => ([] : List Δ)) = [] := fun L => by simp
    rw [e3, List.append_nil]
    refine List.flatMap_congr fun c _ => List.flatMap_congr fun d _ => ?_
    by_cases hcd : c = d
    · subst hcd
      simp [apartK, termW_ne]
    · have hne : termW (.const c) ≠ termW (.const d) := fun h => hcd (termW_inj c d h)
      rw [apartK, if_pos (termW_ne _), if_pos (termW_ne _), if_neg (by simpa using hne)]
      simp [hcd, apartMarks, number, tokens, hm, apartT, termW, varToken]

/-- The conjuncts added by Step 3 on the tokens of a formula. -/
theorem addedW_tokens (φ : Formula ℕ ℕ) :
    addedW (tokens φ) = (addedList (μ := ℕ ⊕ Atom ℕ ℕ) (constList φ)).flatMap
      (fun σ => Token.and :: tokens (number fnum id σ)) :=
  addedWith_tokens _ φ

/-- The function `markT` on a computed word and a fixed token is in polynomial time. -/
theorem pt_markT_const {Ω : Type} [Fintype Ω] {s : List Ω → List Token} (hs : PolyTime s)
    (u : Token) : PolyTime (fun w => markT (s w) u) :=
  pt_markT hs (polyTime_const [u, Token.stop])

/-- The added conjuncts, written out by a polynomial-time `wr`, in polynomial time. -/
theorem pt_addedWith {Δ : Type} [Fintype Δ] {wr : List Token → List Δ} (hwr : PolyTime wr) :
    PolyTime (addedWith wr) := by
  have hl : PolyTime (lefts : List Sym → List Token) := polyTime_lefts
  have h1 : PolyTime (someOneK wr) := by
    refine pt_if (fun u => u.head?.isSome) (pt_head _ polyTime_id) ?_ (polyTime_const [])
    exact polyTime_append (polyTime_comp (polyTime_const_append _ (pt_markT_const hl _)) hwr)
      (polyTime_comp (polyTime_append_const (polyTime_append (polyTime_const_append _
        (pt_markT_const hl _)) (pt_markT_const hl _)) _) hwr)
  have h2 : PolyTime (fun z : List (Sym ⊕ Sym) => apartK wr (lefts z) (rights z)) := by
    have hll : PolyTime (fun z : List (Sym ⊕ Sym) => lefts (lefts z)) :=
      polyTime_comp polyTime_lefts polyTime_lefts
    have hrl : PolyTime (fun z : List (Sym ⊕ Sym) => lefts (rights z)) :=
      polyTime_comp polyTime_rights polyTime_lefts
    exact pt_if (fun z => (lefts z).head?.isSome) (pt_head _ polyTime_lefts)
      (pt_if (fun z => (rights z).head?.isSome) (pt_head _ polyTime_rights)
        (pt_if (fun z => decide (lefts z = rights z)) (polyTime_decide_eq polyTime_lefts
          polyTime_rights) (polyTime_const [])
          (polyTime_comp (polyTime_append (polyTime_const_append _ (pt_markT_const hll _))
            (pt_markT_const hrl _)) hwr))
        (polyTime_const []))
      (polyTime_const [])
  exact polyTime_append (polyTime_comp (g := fun w : List Sym => (w.splitOnP isS).flatMap
    (someOneK wr)) pt_constW (pt_split isS h1))
    (pt_loop2 isS isS h2 pt_constW pt_constW)

/-- The added conjuncts in polynomial time. -/
theorem pt_addedW : PolyTime addedW := pt_addedWith (polyTime_cons _ polyTime_id)

/-! ### The main conjunct on tokens -/

/-- The `k`-th piece of an atom lexeme. -/
def fld (k : ℕ) (u : List Sym) : List Token := lefts (beforeSep isT ((afterSep isT)^[k] u))

/-- After the first `T`, the marked list is the marked rest of the list. -/
theorem afterSep_withMk (p : List Token) (L : List (List Token)) :
    afterSep isT (withMk .T (p :: L)) = withMk .T L := by
  rw [withMk, List.flatMap_cons, List.append_assoc, List.singleton_append]
  refine afterSep_append_cons _ ?_ rfl
  intro x hx
  obtain ⟨t, _, rfl⟩ := List.mem_map.1 hx
  rfl

/-- Before the first `T`, the marked list is its first piece with left letters. -/
theorem beforeSep_withMk (p : List Token) (L : List (List Token)) :
    beforeSep isT (withMk .T (p :: L)) = p.map Sum.inl := by
  rw [withMk, List.flatMap_cons, List.append_assoc, List.singleton_append]
  refine beforeSep_append_cons _ ?_ rfl
  intro x hx
  obtain ⟨t, _, rfl⟩ := List.mem_map.1 hx
  rfl

/-- The `k`-th piece of a list marked with `T` is its `k`-th entry, or empty. -/
theorem fld_withMk (k : ℕ) (L : List (List Token)) : fld k (withMk .T L) = L.getD k [] := by
  induction k generalizing L with
  | zero =>
      cases L with
      | nil => rfl
      | cons p L => simp [fld, beforeSep_withMk]
  | succ k ih =>
      cases L with
      | nil =>
          have : ∀ n, (afterSep isT)^[n] ([] : List Sym) = [] := by
            intro n
            induction n with
            | zero => rfl
            | succ n ihn =>
                rw [Function.iterate_succ_apply', ihn]
                rfl
          simp [fld, withMk, this, beforeSep]
      | cons p L =>
          have := ih L
          simp only [fld] at this ⊢
          rw [Function.iterate_succ_apply, afterSep_withMk, this]
          rfl

/-- The tokens of Steps 2 and 3 on an atom of the input, by its first token. -/
def mainF (i : Option Token) (u : List Sym) : List Token :=
  match i with
  | some .eq => elim2T [Token.eq] (fld 1 u) (fld 2 u) []
  | some .le => elim2T (fld 0 u) (fld 1 u) (fld 2 u) []
  | some .succ => elim2T (fld 0 u) (fld 1 u) (fld 2 u) []
  | some .rel =>
      if decide ((u.filter isT).length = 3) then elim1T (relHdr (fld 0 u)) (fld 1 u) [Token.stop]
      else if decide ((u.filter isT).length = 4) then
        elim2T (relHdr (fld 0 u)) (fld 1 u) (fld 2 u) [Token.stop]
      else freshHdr (lefts u) ++ [Token.x, Token.y, Token.stop]
  | _ => lefts u

/-- The tokens of Steps 2 and 3 on a lexeme. -/
def mainK (u : List Sym) : List Token := mainF (lefts u).head? u

/-- The tokens of Steps 2 and 3 on the formula, from its tokens. -/
def mainW (T : List Token) : List Token := ((lex T).splitOnP isA).flatMap mainK

/-- `mainK` on the lexeme of an atom gives the tokens of its numbered main conjunct. -/
theorem mainK_atomLex (a : Atom ℕ ℕ) :
    mainK (atomLex a) = tokens (number fnum id (mapAtoms elimAtomFn (hatAtom a))) := by
  rw [mainK, lefts_atomLex]
  cases a with
  | eq s t =>
      have h := tokens_elim2 Shape.eq s t
      simp only [atomLex, atomTokens, List.head?_cons, mainF, fld_withMk, atomPieces]
      simpa [hatAtom, mapAtoms, elimAtomFn, hdr, clo] using h.symm
  | ord o s t =>
      have h := tokens_elim2 (Shape.ord o) s t
      cases o <;>
      · simp only [atomLex, atomTokens, ordTokens, List.head?_cons, List.cons_append, mainF,
          fld_withMk, atomPieces]
        simpa [hatAtom, mapAtoms, elimAtomFn, hdr, clo, ordTokens] using h.symm
  | rel P ts =>
      have hc := cntT_atomLex (.rel P ts)
      simp only [atomPieces, List.length_cons, List.length_append, List.length_map,
        ] at hc
      simp only [atomTokens, List.head?_cons, mainF, hc]
      match ts with
      | [] =>
          simp only [List.length_nil]
          simp [hatAtom, tokens_fresh, elim2T, tk, tkOf, Term.x, Term.y, termTokens, varToken,
            lefts_atomLex, atomTokens]
      | [t] =>
          have h := tokens_elim1 (Sum.inl P) t
          simp only [List.length_singleton]
          rw [atomLex, fld_withMk, fld_withMk]
          simp only [atomPieces, List.map_cons, List.map_nil, List.cons_append, List.nil_append]
          have hh : relHdr (Token.rel :: numTokens P) =
              Token.rel :: numTokens (fnum (Sum.inl (Sum.inl P))) := by
            simp [relHdr, fnum, numTokens_8_4]
          simp only [List.getD_cons_zero, List.getD_cons_succ, hh]
          simpa [hatAtom, Formula.rel, mapAtoms, elimAtomFn] using h.symm
      | [s, t] =>
          have h := tokens_elim2 (Shape.rel (Sum.inl P)) s t
          rw [hdr_old] at h
          simp only [List.length_cons, List.length_nil]
          rw [atomLex, fld_withMk, fld_withMk, fld_withMk]
          simp only [atomPieces, List.map_cons, List.map_nil, List.cons_append, List.nil_append]
          simpa [hatAtom, Formula.rel, mapAtoms, elimAtomFn, clo, Shape.mk, Shape.old] using h.symm
      | r :: s :: t :: ts =>
          rw [if_neg (by simp), if_neg (by simp), lefts_atomLex]
          simp [hatAtom, tokens_fresh, elim2T, tk, tkOf, Term.x, Term.y, termTokens, varToken]

/-- `mainW` on the tokens of a formula gives those of its numbered main conjunct. -/
theorem mainW_tokens (φ : Formula ℕ ℕ) :
    mainW (tokens φ) = tokens (number fnum id (mapAtoms elimAtomFn (hat φ))) := by
  have : number fnum id (mapAtoms elimAtomFn (hat φ)) =
      mapAtoms (fun a => number fnum id (mapAtoms elimAtomFn (hatAtom a))) φ := by
    rw [hat_eq_mapAtoms, number_eq_mapAtoms, mapAtoms_mapAtoms, mapAtoms_mapAtoms]
    congr 1
    funext a
    rw [number_eq_mapAtoms, mapAtoms_mapAtoms]
  rw [this, mainW]
  refine pieces_lex_map _ mainK rfl φ (fun a _ => mainK_atomLex a) ?_
  intro t ht _
  cases t <;> simp_all [mainK, mainF, isAtomStart]

/-- The function `fld k` is computable in polynomial time. -/
theorem pt_fld (k : ℕ) : PolyTime (fld k) := by
  have : PolyTime ((afterSep isT)^[k] : List Sym → List Sym) := by
    induction k with
    | zero => exact polyTime_id
    | succ k ih =>
        exact polyTime_of_eq (polyTime_comp ih (polyTime_afterSep isT))
          fun w => (Function.iterate_succ_apply' _ _ _).symm
  exact polyTime_comp (polyTime_comp this (polyTime_beforeSep isT)) polyTime_lefts

/-- The function `mainK` is computable in polynomial time. -/
theorem pt_mainK : PolyTime mainK := by
  have hsel : ∀ i : Option Token, PolyTime (fun u : List Sym => [decide ((lefts u).head? = i)]) :=
    fun i => pt_head (fun o => decide (o = i)) polyTime_lefts
  have h3 : PolyTime (fun u : List Sym => [decide ((u.filter isT).length = 3)]) :=
    polyTime_of_eq (polyTime_decide_length_eq (polyTime_filter isT)
      (polyTime_const [(), (), ()])) fun u => by simp
  have h4 : PolyTime (fun u : List Sym => [decide ((u.filter isT).length = 4)]) :=
    polyTime_of_eq (polyTime_decide_length_eq (polyTime_filter isT)
      (polyTime_const [(), (), (), ()])) fun u => by simp
  have hrel : PolyTime (fun u => relHdr (fld 0 u)) :=
    polyTime_const_append _ (polyTime_comp (pt_fld 0) polyTime_tail)
  have hb : ∀ i, PolyTime (mainF i) := by
    intro i
    rcases i with _ | t
    · exact polyTime_lefts
    · cases t
      case eq => exact pt_elim2T (polyTime_const _) (pt_fld 1) (pt_fld 2) _
      case le => exact pt_elim2T (pt_fld 0) (pt_fld 1) (pt_fld 2) _
      case succ => exact pt_elim2T (pt_fld 0) (pt_fld 1) (pt_fld 2) _
      case rel =>
        exact pt_if _ h3 (pt_elim1T hrel (pt_fld 1) _) (pt_if _ h4
          (pt_elim2T hrel (pt_fld 1) (pt_fld 2) _)
          (polyTime_append_const (pt_freshHdr polyTime_lefts) _))
      all_goals exact polyTime_of_eq polyTime_lefts fun _ => rfl
  exact polyTime_cases (fun u => (lefts u).head?) hsel mainF hb

/-- The function `mainW` is computable in polynomial time. -/
theorem pt_mainW : PolyTime mainW :=
  polyTime_comp (g := fun w : List Sym => (w.splitOnP isA).flatMap mainK) pt_lex
    (pt_split isA pt_mainK)

/-! ### Steps 2 and 3 on tokens -/

/-- Numbering a big conjunction is the big conjunction of the numbered conjuncts. -/
theorem number_bigAnd {ν' κ' : Type} (f : ν' → ℕ) (g : κ' → ℕ) (L : List (Formula ν' κ')) :
    number f g (Formula.bigAnd L) = Formula.bigAnd (L.map (number f g)) := by
  induction L with
  | nil => rfl
  | cons σ L ih => simp [Formula.bigAnd, number, ih]

/-- Replacing atoms in a big conjunction is done conjunct by conjunct. -/
theorem mapAtoms_bigAnd {ν' κ' ν'' κ'' : Type} (G : Atom ν' κ' → Formula ν'' κ'')
    (L : List (Formula ν' κ')) :
    mapAtoms G (Formula.bigAnd L) = Formula.bigAnd (L.map (mapAtoms G)) := by
  induction L with
  | nil => rfl
  | cons σ L ih => simp [Formula.bigAnd, mapAtoms, ih]

/-- The tokens of a big conjunction are `and` and the tokens of each conjunct, then `verum`. -/
theorem tokens_bigAnd (L : List (Formula ℕ ℕ)) :
    tokens (Formula.bigAnd L) = L.flatMap (fun σ => Token.and :: tokens σ) ++ [Token.verum] := by
  induction L with
  | nil => rfl
  | cons σ L ih => simp [Formula.bigAnd, tokens, ih]

/-- Steps 2 and 3 and the numbering, on tokens. -/
def stepsW (T : List Token) : List Token :=
  [Token.and, Token.and, Token.all, Token.x, Token.all, Token.y] ++ mainW T ++ heartsW T ++
    [Token.verum] ++ addedW T ++ [Token.verum]

/-- `stepsW` on the tokens of a formula gives the tokens of its numbered output `phi3`. -/
theorem stepsW_tokens (ψ : Formula ℕ ℕ) :
    stepsW (tokens ψ) = tokens (number fnum id (phi3 ψ)) := by
  rw [phi3, number_bigAnd, List.map_cons, tokens_bigAnd, elimF, mapAtoms_bigAnd, number_bigAnd,
    List.map_map, List.flatMap_cons, l2, List.map_cons, Formula.bigAnd, tokens, tokens_bigAnd,
    List.flatMap_map, List.flatMap_map]
  simp only [Function.comp_def, mapAtoms, number, tokens, varToken]
  rw [stepsW, mainW_tokens, heartsW_tokens, addedW_tokens]
  simp [elimF]

/-- The function `stepsW` is computable in polynomial time. -/
theorem pt_stepsW : PolyTime stepsW :=
  polyTime_append_const (polyTime_append (polyTime_append_const (polyTime_append
    (polyTime_const_append _ pt_mainW) pt_heartsW) _) pt_addedW) _

/-! ### Reading and writing tokens -/

/-- The tokens of a binary word, five bits each. -/
def dec (w : Word) : List Token :=
  (blocksOfWidth 5 w).flatMap (fun b => (CodeFacts.tokenOf b).toList)

/-- Reading back the bits of a list of tokens gives the list of tokens. -/
theorem dec_bits (l : List Token) : dec (l.flatMap Token.bits) = l := by
  have h : l.flatMap Token.bits = (l.map Token.bits).flatten := by simp [List.flatMap]
  rw [dec, h, blocksOfWidth_flatten (by norm_num) _ (by simp [CodeFacts.bits_length])]
  simp [List.flatMap_map, CodeFacts.tokenOf_bits]

/-- Reading the code of a formula gives its tokens. -/
theorem dec_code (φ : Formula ℕ ℕ) : dec (code φ) = tokens φ := dec_bits _

/-- Reading a binary word as tokens is computable in polynomial time. -/
theorem pt_dec : PolyTime dec := polyTime_flatMap_blocksOfWidth 5 _

/-- Writing tokens as a binary word is computable in polynomial time. -/
theorem pt_enc : PolyTime (List.flatMap Token.bits) := polyTime_flatMap _

/-- Splitting a word into tokens bit by bit, from an empty block, appends the tokens of its
blocks of five bits. -/
theorem foldl_toksStep_dec (w : Word) (out : List Token) :
    (w.foldl CodeFacts.toksStep ([], out)).2 = out ++ dec w := by
  suffices h : ∀ (n : ℕ) (w : Word), w.length ≤ n → ∀ out : List Token,
      (w.foldl CodeFacts.toksStep ([], out)).2 = out ++ dec w from h w.length w le_rfl out
  intro n
  induction n with
  | zero => intro w hw out; rw [List.length_eq_zero_iff.1 (Nat.le_zero.1 hw)]; simp [dec]
  | succ n ih =>
    intro w hw out
    match w, hw with
    | [], _ => simp [dec]
    | [a], _ => simp [dec, blocksOfWidth, CodeFacts.toksStep, tokenOf_short]
    | [a, b], _ => simp [dec, blocksOfWidth, CodeFacts.toksStep, tokenOf_short]
    | [a, b, c], _ => simp [dec, blocksOfWidth, CodeFacts.toksStep, tokenOf_short]
    | [a, b, c, d], _ => simp [dec, blocksOfWidth, CodeFacts.toksStep, tokenOf_short]
    | a :: b :: c :: d :: e :: r, hw =>
      have h1 : (a :: b :: c :: d :: e :: r).foldl CodeFacts.toksStep ([], out) =
          r.foldl CodeFacts.toksStep ([], match CodeFacts.tokenOf [a, b, c, d, e] with
            | some t => out ++ [t]
            | none => out) := rfl
      have h2 : dec (a :: b :: c :: d :: e :: r) =
          (CodeFacts.tokenOf [a, b, c, d, e]).toList ++ dec r := by
        rw [dec, blocksOfWidth]; simp [dec]
      rw [h1, ih r (by simp at hw; omega), h2]
      cases CodeFacts.tokenOf [a, b, c, d, e] <;> simp

/-- The tokens found by the splitting `CodeFacts.toks`, bit by bit, are the tokens `dec` of
the blocks of five bits. -/
theorem toks_eq_dec (w : Word) : CodeFacts.toks w = dec w := by
  simpa [CodeFacts.toks] using foldl_toksStep_dec w []

/-! ### The guess, read from the guessed tokens -/

/-- The token `and`, which ends an entry of the table of a guess. -/
def isAndT : Token → Bool
  | .and => true
  | _ => false

/-- The constant of an entry of the table. -/
def keyE (e : List Token) : List Token := beforeSep isStopT e

/-- The representative of an entry of the table. -/
def valE (e : List Token) : List Token := beforeSep isStopT (afterSep isStopT e)

/-- The representative of an entry, if the entry is for the digits `w`. -/
def candK (e w : List Token) : List Token :=
  if decide (keyE e = w) then valE e ++ [Token.stop] else []

/-- The representative of the digits `w` in the table `Y`: that of its first entry, and `w`
itself if there is none. -/
def lookupW (w Y : List Token) : List Token :=
  beforeSep isStopT ((Y.splitOnP isAndT).flatMap (fun e => candK e w) ++ w ++ [Token.stop])

/-- No letter before the first separator `stop` is the token `stop`. -/
theorem isStopT_beforeSep (w : List Token) : ∀ a ∈ beforeSep isStopT w, isStopT a = false :=
  fun _ hx => by simpa using not_p_of_mem_beforeSep hx

/-- A lookup returns the word itself or the representative of an entry with that key. -/
theorem lookup_cases (w : List Token) (hw : ∀ a ∈ w, isStopT a = false) (E : List (List Token)) :
    beforeSep isStopT (E.flatMap (fun e => candK e w) ++ w ++ [Token.stop]) = w ∨
      ∃ e ∈ E, keyE e = w ∧
        valE e = beforeSep isStopT (E.flatMap (fun e => candK e w) ++ w ++ [Token.stop]) := by
  induction E with
  | nil =>
      left
      simpa using beforeSep_append_cons [] hw rfl
  | cons e E ih =>
      by_cases he : keyE e = w
      · right
        refine ⟨e, by simp, he, ?_⟩
        simp only [List.flatMap_cons, candK, he, decide_true, if_true, List.append_assoc,
          List.singleton_append]
        exact (beforeSep_append_cons _ (isStopT_beforeSep _) rfl).symm
      · have hc : candK e w = [] := by simp [candK, he]
        simp only [List.flatMap_cons, hc, List.nil_append]
        rcases ih with h | ⟨e', he', h1, h2⟩
        · exact Or.inl h
        · exact Or.inr ⟨e', by simp [he'], h1, h2⟩

/-- The lookup of a key returns the value of the first entry with that key. -/
theorem lookup_first (w v : List Token) (hv : ∀ a ∈ v, isStopT a = false)
    (E E₂ : List (List Token)) (r : List Token) (hE : ∃ e ∈ E, keyE e = w)
    (hval : ∀ e ∈ E, keyE e = w → valE e = v) :
    beforeSep isStopT ((E ++ E₂).flatMap (fun e => candK e w) ++ r) = v := by
  induction E with
  | nil => simp at hE
  | cons e E ih =>
      by_cases he : keyE e = w
      · simp only [List.cons_append, List.flatMap_cons, candK, he, decide_true, if_true,
          List.append_assoc, hval e (by simp) he]
        exact beforeSep_append_cons _ hv rfl
      · have hc : candK e w = [] := by simp [candK, he]
        simp only [List.cons_append, List.flatMap_cons, hc, List.nil_append]
        obtain ⟨e', he', hk⟩ := hE
        rcases List.mem_cons.1 he' with rfl | he''
        · exact absurd hk he
        · exact ih ⟨e', he'', hk⟩ fun e₁ h₁ => hval e₁ (by simp [h₁])

/-- The function `lookupW` on computed arguments is computable in polynomial time. -/
theorem pt_lookupW {Ω : Type} [Fintype Ω] {w Y : List Ω → List Token} (hw : PolyTime w)
    (hY : PolyTime Y) : PolyTime (fun x => lookupW (w x) (Y x)) := by
  have hK : PolyTime (fun z : List (Token ⊕ Token) => candK (lefts z) (rights z)) :=
    pt_if (fun z => decide (keyE (lefts z) = rights z))
      (polyTime_decide_eq (polyTime_comp polyTime_lefts (polyTime_beforeSep isStopT))
        polyTime_rights)
      (polyTime_append_const (polyTime_comp (g := beforeSep isStopT) (polyTime_comp
        (g := afterSep isStopT) polyTime_lefts (polyTime_afterSep isStopT))
        (polyTime_beforeSep isStopT)) _) (polyTime_const [])
  exact polyTime_comp (polyTime_append_const (polyTime_append
    (pt_piecesK isAndT (K := candK) hK hY hw) hw) _) (polyTime_beforeSep isStopT)

/-- The hits of the digits `v` among the constants `CW`, given as pieces. -/
def cdHits (v : List Token) (CW : List Sym) : List Unit :=
  (CW.splitOnP isS).flatMap
    (fun u => if decide (lefts u = Token.const :: v ++ [Token.stop]) then [()] else [])

/-- The function `cdHits` on computed arguments is computable in polynomial time. -/
theorem pt_cdHits {Ω : Type} [Fintype Ω] {v : List Ω → List Token} {CW : List Ω → List Sym}
    (hv : PolyTime v) (hCW : PolyTime CW) : PolyTime (fun x => cdHits (v x) (CW x)) := by
  have hK : PolyTime (fun z : List (Sym ⊕ Token) =>
      if decide (lefts (lefts z) = Token.const :: rights z ++ [Token.stop]) then [()] else []) :=
    pt_if _ (polyTime_decide_eq (polyTime_comp polyTime_lefts polyTime_lefts)
      (polyTime_cons _ (polyTime_append_const polyTime_rights _)))
      (polyTime_const [()]) (polyTime_const [])
  exact pt_piecesK isS (K := fun u v => if decide (lefts u = Token.const :: v ++ [Token.stop])
    then [()] else []) hK hCW hv

/-- The bad entries of the table `Y` for the input tokens `T`: non-empty entries whose
representative is not a constant of the input or not its own representative. -/
def badW (T Y : List Token) : List Unit :=
  (Y.splitOnP isAndT).flatMap (fun e =>
    if e.head?.isSome then
      (if (cdHits (valE e) (constW T)).head?.isSome then
        (if decide (lookupW (valE e) Y = valE e) then [] else [()]) else [()])
    else [])

/-- The function `badW` on computed arguments is computable in polynomial time. -/
theorem pt_badW {Ω : Type} [Fintype Ω] {T Y : List Ω → List Token} (hT : PolyTime T)
    (hY : PolyTime Y) : PolyTime (fun x => badW (T x) (Y x)) := by
  have hP : PolyTime (fun x => (Y x).map Sum.inl ++ ((constW (T x)).map Sum.inr :
      List (Token ⊕ Sym))) := polyTime_tagged hY (polyTime_comp (g := constW) hT pt_constW)
  have hv : PolyTime (fun z : List (Token ⊕ (Token ⊕ Sym)) => valE (lefts z)) :=
    polyTime_comp (g := beforeSep isStopT) (polyTime_comp (g := afterSep isStopT)
      polyTime_lefts (polyTime_afterSep isStopT)) (polyTime_beforeSep isStopT)
  have hYz : PolyTime (fun z : List (Token ⊕ (Token ⊕ Sym)) => lefts (rights z)) :=
    polyTime_comp polyTime_rights polyTime_lefts
  have hCz : PolyTime (fun z : List (Token ⊕ (Token ⊕ Sym)) => rights (rights z)) :=
    polyTime_comp polyTime_rights polyTime_rights
  have hK : PolyTime (fun z : List (Token ⊕ (Token ⊕ Sym)) =>
      if (lefts z).head?.isSome then
        (if (cdHits (valE (lefts z)) (rights (rights z))).head?.isSome then
          (if decide (lookupW (valE (lefts z)) (lefts (rights z)) = valE (lefts z)) then []
            else [()]) else [()])
      else []) :=
    pt_if _ (pt_head _ polyTime_lefts)
      (pt_if _ (pt_head _ (pt_cdHits hv hCz))
        (pt_if _ (polyTime_decide_eq (pt_lookupW hv hYz) hv) (polyTime_const [])
          (polyTime_const [()])) (polyTime_const [()]))
      (polyTime_const [])
  refine polyTime_of_eq (pt_piecesK isAndT (K := fun e P =>
      if e.head?.isSome then
        (if (cdHits (valE e) (rights P)).head?.isSome then
          (if decide (lookupW (valE e) (lefts P) = valE e) then [] else [()]) else [()])
      else []) hK hY hP) fun x => ?_
  simp [badW]

/-- The table of a guess, if it has no bad entries; the empty table otherwise. -/
def clean (T Y : List Token) : List Token := if (badW T Y).head?.isSome then [] else Y

/-- The function `clean` on computed arguments is computable in polynomial time. -/
theorem pt_clean {Ω : Type} [Fintype Ω] {T Y : List Ω → List Token} (hT : PolyTime T)
    (hY : PolyTime Y) : PolyTime (fun x => clean (T x) (Y x)) :=
  pt_if _ (pt_head _ (pt_badW hT hY)) (polyTime_const []) hY

/-- A piece of an atom, with the digits of a constant replaced by those of its
representative. -/
def renP (v : List Sym) (Y : List Token) : List Token :=
  if hConst v.head? then
    Token.const :: lookupW (beforeSep isStopT (lefts v).tail) Y ++ [Token.stop]
  else lefts v

/-- Step 1 on a lexeme. -/
def renK (u : List Sym) (Y : List Token) : List Token := (u.splitOnP isT).flatMap (renP · Y)

/-- Step 1 on tokens, for the table `Y`. -/
def renW (T Y : List Token) : List Token := ((lex T).splitOnP isA).flatMap (renK · Y)

/-- The function `renW` on computed arguments is computable in polynomial time. -/
theorem pt_renW {Ω : Type} [Fintype Ω] {T Y : List Ω → List Token} (hT : PolyTime T)
    (hY : PolyTime Y) : PolyTime (fun x => renW (T x) (Y x)) := by
  have hP : PolyTime (fun z : List (Sym ⊕ Token) => renP (lefts z) (rights z)) :=
    pt_if _ (pt_head hConst polyTime_lefts)
      (polyTime_cons _ (polyTime_append_const (pt_lookupW (polyTime_comp (g := beforeSep isStopT)
        (polyTime_comp (g := List.tail) (polyTime_comp polyTime_lefts polyTime_lefts)
        polyTime_tail) (polyTime_beforeSep isStopT)) polyTime_rights) _))
      (polyTime_comp polyTime_lefts polyTime_lefts)
  have hK : PolyTime (fun z : List (Sym ⊕ Token) => renK (lefts z) (rights z)) :=
    pt_piecesK isT (K := renP) hP polyTime_lefts polyTime_rights
  have hX : PolyTime (fun x => lex (T x)) := polyTime_comp (g := lex) hT pt_lex
  exact polyTime_of_eq (pt_piecesK isA (K := renK) (X := fun x => lex (T x)) (P := Y) hK hX hY)
    fun x => rfl

/-! ### Step 1 on tokens -/

/-- The tokens of the word of a constant term are `const` followed by its digits and `stop`. -/
theorem lefts_termW_const (c : ℕ) :
    lefts (termW (.const c)) = Token.const :: (digits c ++ [Token.stop]) := by
  simp [termW, termTokens, numTokens_eq]

/-- Renaming a term word by the table `Y` gives the tokens of the renamed term. -/
theorem renP_termW (r : ℕ → ℕ) (Y : List Token) (t : Term ℕ)
    (h : ∀ c, t = .const c → lookupW (digits c) Y = digits (r c)) :
    renP (termW t) Y = termTokens (renTerm r t) := by
  cases t with
  | var v => cases v <;> simp [renP, termW, termTokens, varToken, hConst, renTerm]
  | const c =>
      have hb : beforeSep isStopT (digits c ++ [Token.stop]) = digits c :=
        beforeSep_append_cons [] (isStopT_digits c) rfl
      have hh : hConst (termW (.const c)).head? = true := rfl
      rw [renP, if_pos hh, lefts_termW_const, List.tail_cons, hb, h c rfl]
      simp [renTerm, termTokens, numTokens_eq]

/-- Renaming the lexeme of an atom by the table `Y` gives the tokens of the renamed atom. -/
theorem renK_atomLex (r : ℕ → ℕ) (Y : List Token) (a : Atom ℕ ℕ)
    (h : ∀ c, Term.const c ∈ a.terms → lookupW (digits c) Y = digits (r c)) :
    renK (atomLex a) Y = atomTokens (renAtom r a) := by
  have hts : ∀ ts : List (Term ℕ), (∀ c, Term.const c ∈ ts → lookupW (digits c) Y =
      digits (r c)) → ((ts.map termTokens).map (List.map Sum.inl)).flatMap (renP · Y) =
        (ts.map (renTerm r)).flatMap termTokens := by
    intro ts hts
    induction ts with
    | nil => rfl
    | cons t ts ih =>
        simp only [List.map_cons, List.flatMap_cons]
        rw [ih (fun c hc => hts c (by simp [hc]))]
        congr 1
        exact renP_termW r Y t (fun c hc => hts c (by simp [hc]))
  have h0 : renP [] Y = [] := rfl
  have hl : ∀ l : List Token, hConst (l.map (Sum.inl : Token → Sym)).head? = false →
      renP (l.map Sum.inl) Y = l := fun l hl => by
    unfold renP
    rw [hl]
    simp
  have hP : ∀ t : Term ℕ, Term.const ⁻¹' {t} ⊆ {c | lookupW (digits c) Y = digits (r c)} →
      renP ((termTokens t).map Sum.inl) Y = termTokens (renTerm r t) := fun t ht =>
    renP_termW r Y t fun c hc => ht (by simp [hc])
  rw [renK, atomLex_split]
  cases a with
  | eq s t =>
      simp only [atomPieces, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, h0]
      rw [hP s (fun c hc => h c (by simp_all [Atom.terms])),
        hP t (fun c hc => h c (by simp_all [Atom.terms]))]
      simp [renAtom, atomTokens, renP, hConst]
  | ord o s t =>
      simp only [atomPieces, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, h0]
      rw [hP s (fun c hc => h c (by simp_all [Atom.terms])),
        hP t (fun c hc => h c (by simp_all [Atom.terms])),
        hl (ordTokens o) (by cases o <;> rfl)]
      simp [renAtom, atomTokens]
  | rel P ts =>
      simp only [atomPieces, List.map_cons, List.map_append, List.map_nil, List.cons_append,
        List.flatMap_cons, List.flatMap_append, List.flatMap_nil, List.append_nil, h0]
      rw [hts ts h]
      have e1 : renP (Sum.inl Token.rel :: (numTokens P).map Sum.inl) Y =
          Token.rel :: numTokens P := hl (Token.rel :: numTokens P) rfl
      have e2 : renP [Sum.inl Token.stop] Y = [Token.stop] := hl [Token.stop] rfl
      rw [e1, e2]
      simp [renAtom, atomTokens, List.flatMap_map]

/-- A constant of a term of an atom of a formula is in its list of constants. -/
theorem term_mem_constList (φ : Formula ℕ ℕ) (a : Atom ℕ ℕ) (ha : a ∈ atomList φ) (c : ℕ)
    (hc : Term.const c ∈ a.terms) : c ∈ constList φ := by
  simp only [constList, List.mem_flatMap, List.mem_filterMap]
  exact ⟨a, ha, Term.const c, hc, rfl⟩

/-- `renW` on the tokens of a formula gives those of the renamed formula. -/
theorem renW_tokens (φ : Formula ℕ ℕ) (Y : List Token) (r : ℕ → ℕ)
    (h : ∀ c ∈ constList φ, lookupW (digits c) Y = digits (r c)) :
    renW (tokens φ) Y = tokens (ren r φ) := by
  rw [ren_eq_mapAtoms, renW]
  refine pieces_lex_map _ (renK · Y) rfl φ (fun a ha => ?_) ?_
  · rw [renK_atomLex r Y a fun c hc => h c (term_mem_constList φ a ha c hc)]
    rfl
  · intro t ht htc
    rw [renK, splitOnP_single _ _ (by simp [isT])]
    cases t <;> simp_all [renP, hConst]

/-- The number of a word of digits. -/
def numOf (w : List Token) : ℕ := binValue (w.map (fun a => decide (a = Token.one)))

/-- Reading back the digits of a number gives the number. -/
theorem numOf_digits (n : ℕ) : numOf (digits n) = n := by
  have : (digits n).map (fun a => decide (a = Token.one)) = Nat.bits n := by
    simp only [digits, List.map_map]
    conv_rhs => rw [← List.map_id (Nat.bits n)]
    congr 1
    funext b
    cases b <;> rfl
  rw [numOf, this, binValue_bits]

/-- The digits of a number determine the number. -/
theorem digits_inj {c d : ℕ} (h : digits c = digits d) : c = d := by
  rw [← numOf_digits c, h, numOf_digits]

/-- The representatives guessed by a run: those of the cleaned table. -/
def guessOf (T Y : List Token) (c : ℕ) : ℕ := numOf (lookupW (digits c) (clean T Y))

/-- In the empty table, a lookup of a key returns the key. -/
theorem lookup_nil (w : List Token) (hw : ∀ a ∈ w, isStopT a = false) : lookupW w [] = w := by
  rcases lookup_cases w hw [[]] with h | ⟨e, he, h1, h2⟩
  · exact h
  · simp only [List.mem_singleton] at he
    subst he
    unfold lookupW
    rw [show List.splitOnP isAndT ([] : List Token) = [[]] from rfl, ← h2]
    exact (show valE [] = keyE [] from rfl).trans h1

/-- In a table with no bad entry, a non-empty entry has a constant as its value and is stable. -/
theorem badW_nil {T Y : List Token} (h : badW T Y = []) (e : List Token)
    (he : e ∈ Y.splitOnP isAndT) (hne : e.head?.isSome = true) :
    (cdHits (valE e) (constW T)).head?.isSome = true ∧ lookupW (valE e) Y = valE e := by
  rw [badW, List.flatMap_eq_nil_iff] at h
  have := h e he
  rw [if_pos hne] at this
  split_ifs at this with h1 h2
  · exact ⟨h1, by simpa using h2⟩

/-- A hit of some digits among the constants of a formula means they are those of a constant. -/
theorem cdHits_tokens {φ : Formula ℕ ℕ} {v : List Token}
    (h : (cdHits v (constW (tokens φ))).head?.isSome = true) :
    ∃ d ∈ constList φ, v = digits d := by
  rw [cdHits, constW_split] at h
  simp only [List.flatMap_append, List.flatMap_map, List.flatMap_cons, List.flatMap_nil,
    lefts_nil] at h
  have hn : ¬ ([] : List Token) = Token.const :: (v ++ [Token.stop]) := by simp
  simp only [List.cons_append, hn, decide_false, Bool.false_eq_true, if_false,
    List.append_nil] at h
  obtain ⟨d, hd, hd'⟩ : ∃ d ∈ constList φ, lefts (termW (.const d)) =
      Token.const :: (v ++ [Token.stop]) := by
    by_contra hc'
    have hc : ∀ d ∈ constList φ, ¬ lefts (termW (.const d)) =
        Token.const :: (v ++ [Token.stop]) := fun d hd h => hc' ⟨d, hd, h⟩
    have : (constList φ).flatMap (fun d => if decide (lefts (termW (.const d)) =
        Token.const :: (v ++ [Token.stop])) = true then [()] else []) = [] := by
      rw [List.flatMap_eq_nil_iff]
      intro d hd
      simp [hc d hd]
    rw [this] at h
    simp at h
  refine ⟨d, hd, ?_⟩
  rw [lefts_termW_const] at hd'
  simpa using hd'.symm

/-- A lookup in the cleaned table is a fixed point or leads to a constant of the formula. -/
theorem guess_cases (φ : Formula ℕ ℕ) (Y : List Token) (c : ℕ) :
    lookupW (digits c) (clean (tokens φ) Y) = digits c ∨
      ∃ d ∈ constList φ, lookupW (digits c) (clean (tokens φ) Y) = digits d ∧
        lookupW (digits d) (clean (tokens φ) Y) = digits d := by
  unfold clean
  split_ifs with hb
  · exact Or.inl (lookup_nil _ (isStopT_digits c))
  · have hb' : badW (tokens φ) Y = [] := by
      cases h : badW (tokens φ) Y with
      | nil => rfl
      | cons a l => simp [h] at hb
    rcases lookup_cases (digits c) (isStopT_digits c) (Y.splitOnP isAndT) with h | ⟨e, he, h1, h2⟩
    · exact Or.inl h
    · by_cases hne : e.head?.isSome = true
      · obtain ⟨hcd, hl⟩ := badW_nil hb' e he hne
        obtain ⟨d, hd, hvd⟩ := cdHits_tokens hcd
        refine Or.inr ⟨d, hd, ?_, ?_⟩
        · unfold lookupW
          rw [← h2, hvd]
        · rw [← hvd]
          exact hl
      · have he0 : e = [] := by
          cases e with
          | nil => rfl
          | cons a l => simp at hne
        subst he0
        left
        unfold lookupW
        rw [← h2]
        exact (show valE [] = keyE [] from rfl).trans h1

/-- The function read from the guessed tokens is a guess for the formula. -/
theorem guessOf_isGuess (φ : Formula ℕ ℕ) (Y : List Token) : IsGuess φ (guessOf (tokens φ) Y) := by
  intro c hc
  rcases guess_cases φ Y c with h | ⟨d, hd, h1, h2⟩
  · have e : guessOf (tokens φ) Y c = c := by rw [guessOf, h, numOf_digits]
    rw [e, e]
    exact ⟨hc, rfl⟩
  · have e1 : guessOf (tokens φ) Y c = d := by rw [guessOf, h1, numOf_digits]
    have e2 : guessOf (tokens φ) Y d = d := by rw [guessOf, h2, numOf_digits]
    rw [e1, e2]
    exact ⟨(mem_constList φ d).1 hd, rfl⟩

/-- The lookup of the digits of `c` in the cleaned table gives the digits of `guessOf T Y c`. -/
theorem guessOf_lookup (φ : Formula ℕ ℕ) (Y : List Token) (c : ℕ) :
    lookupW (digits c) (clean (tokens φ) Y) = digits (guessOf (tokens φ) Y c) := by
  rcases guess_cases φ Y c with h | ⟨d, _, h1, _⟩
  · rw [guessOf, h, numOf_digits]
  · rw [guessOf, h1, numOf_digits]

/-! ### The procedure -/

/-- The function computed by the procedure: Steps 1 to 3 and the numbering, on codes. -/
def runF (x y : Word) : Word :=
  (stepsW (renW (dec x) (clean (dec x) (dec y)))).flatMap Token.bits

/-- The procedure `runF` for Steps 1 to 3 is computable in polynomial time. -/
theorem pt_runF : PolyTime₂ runF := by
  have hx : PolyTime (fun z => dec (pairFst z)) :=
    polyTime_comp (g := dec) polyTime_pairFst pt_dec
  have hy : PolyTime (fun z => dec (pairSnd z)) :=
    polyTime_comp (g := dec) polyTime_pairSnd pt_dec
  exact polyTime_comp (g := List.flatMap Token.bits) (polyTime_comp (g := stepsW)
    (pt_renW hx (pt_clean hx hy)) pt_stepsW) pt_enc

/-- On the code of a formula, `runF` writes the output of the guess read from the word. -/
theorem runF_code (φ : Formula ℕ ℕ) (y : Word) :
    runF (code φ) y = code (outF φ (guessOf (tokens φ) (dec y))) := by
  rw [runF, dec_code, renW_tokens φ _ (guessOf (tokens φ) (dec y))
    (fun c _ => guessOf_lookup φ _ c), stepsW_tokens]
  rfl

/-! ### The table of a guess -/

/-- The entry of the table of the guess `r` for the constant `c`. -/
def entryT (r : ℕ → ℕ) (c : ℕ) : List Token :=
  digits c ++ [Token.stop] ++ digits (r c) ++ [Token.stop]

/-- The table of the guess `r`, as guessed tokens. -/
def tableT (φ : Formula ℕ ℕ) (r : ℕ → ℕ) : List Token :=
  (constList φ).flatMap (fun c => entryT r c ++ [Token.and])

/-- No digit token of a number is the token `and`. -/
theorem isAndT_digits (n : ℕ) : ∀ a ∈ digits n, isAndT a = false := by
  intro a ha
  obtain ⟨b, _, rfl⟩ := List.mem_map.1 ha
  cases b <;> rfl

/-- The table of a guess splits at `and` into the entries of the constants of the formula. -/
theorem table_split (φ : Formula ℕ ℕ) (r : ℕ → ℕ) :
    (tableT φ r).splitOnP isAndT = (constList φ).map (entryT r) ++ [[]] := by
  refine split_sep isAndT Token.and rfl (entryT r) _ fun c _ a ha => ?_
  simp only [entryT, List.mem_append, List.mem_singleton] at ha
  rcases ha with ((h | rfl) | h) | rfl
  · exact isAndT_digits c a h
  · rfl
  · exact isAndT_digits _ a h
  · rfl

/-- The key of the entry of a constant is the digits of the constant. -/
theorem keyE_entry (r : ℕ → ℕ) (c : ℕ) : keyE (entryT r c) = digits c := by
  rw [keyE, entryT, List.append_assoc, List.append_assoc, List.singleton_append]
  exact beforeSep_append_cons _ (isStopT_digits c) rfl

/-- The value of the entry of a constant is the digits of its representative. -/
theorem valE_entry (r : ℕ → ℕ) (c : ℕ) : valE (entryT r c) = digits (r c) := by
  rw [valE, entryT, List.append_assoc, List.append_assoc, List.singleton_append,
    afterSep_append_cons _ (isStopT_digits c) rfl]
  exact beforeSep_append_cons _ (isStopT_digits _) rfl

/-- A lookup of a constant of the formula in the table of a guess gives its representative. -/
theorem lookup_table (φ : Formula ℕ ℕ) (r : ℕ → ℕ) (c : ℕ) (hc : c ∈ constList φ) :
    lookupW (digits c) (tableT φ r) = digits (r c) := by
  rw [lookupW, table_split, List.append_assoc]
  refine lookup_first (digits c) (digits (r c)) (isStopT_digits _) _ [[]] _
    ⟨entryT r c, List.mem_map_of_mem hc, keyE_entry r c⟩ fun e he hk => ?_
  obtain ⟨d, _, rfl⟩ := List.mem_map.1 he
  rw [keyE_entry] at hk
  rw [digits_inj hk, valE_entry]

/-- The digits of a constant of a formula hit among the constants of its tokens. -/
theorem cdHits_mem (φ : Formula ℕ ℕ) (d : ℕ) (hd : d ∈ constList φ) :
    (cdHits (digits d) (constW (tokens φ))).head?.isSome = true := by
  rw [cdHits, constW_split]
  have hne : (((constList φ).map (fun c => termW (.const c)) ++ [[]]).flatMap
      (fun u => if decide (lefts u = Token.const :: digits d ++ [Token.stop]) then [()]
        else [])) ≠ [] := by
    intro h
    rw [List.flatMap_eq_nil_iff] at h
    have := h (termW (.const d)) (List.mem_append_left _ (List.mem_map_of_mem hd))
    simp [lefts_termW_const] at this
  cases h : (((constList φ).map (fun c => termW (.const c)) ++ [[]]).flatMap
      (fun u => if decide (lefts u = Token.const :: digits d ++ [Token.stop]) then [()]
        else [])) with
  | nil => exact absurd h hne
  | cons a l => rfl

/-- Cleaning the table of a guess leaves it unchanged. -/
theorem clean_table (φ : Formula ℕ ℕ) (r : ℕ → ℕ) (hr : IsGuess φ r) :
    clean (tokens φ) (tableT φ r) = tableT φ r := by
  have hb : badW (tokens φ) (tableT φ r) = [] := by
    rw [badW, List.flatMap_eq_nil_iff]
    intro e he
    rw [table_split] at he
    rcases List.mem_append.1 he with he | he
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 he
      have hrc := hr c ((mem_constList φ c).1 hc)
      have hrc' : r c ∈ constList φ := (mem_constList φ _).2 hrc.1
      have hne : (entryT r c).head?.isSome = true := by
        cases h : digits c <;> simp [entryT, h]
      rw [if_pos hne, valE_entry, if_pos (cdHits_mem φ _ hrc'), lookup_table φ r _ hrc', hrc.2]
      simp
    · simp only [List.mem_singleton] at he
      subst he
      rfl
  simp [clean, hb]

/-- On the table of a guess, `runF` writes the code of the output for that guess. -/
theorem runF_table (φ : Formula ℕ ℕ) (r : ℕ → ℕ) (hr : IsGuess φ r) :
    runF (code φ) ((tableT φ r).flatMap Token.bits) = code (outF φ r) := by
  rw [runF, dec_code, dec_bits, clean_table φ r hr,
    renW_tokens φ _ r (fun c hc => lookup_table φ r c hc), stepsW_tokens]
  rfl

/-! ### The number of guessed bits -/

/-- The bits of a list of tokens are five times as many as the tokens. -/
theorem length_bits (l : List Token) : (l.flatMap Token.bits).length = 5 * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      rw [List.flatMap_cons, List.length_append, ih, CodeFacts.bits_length, List.length_cons]
      ring

/-- The constants of a list of terms, as tokens, are a sublist of the tokens of the terms. -/
theorem terms_sublist (ts : List (Term ℕ)) :
    List.Sublist ((ts.filterMap termConst).flatMap (fun c => Token.const :: numTokens c))
      (ts.flatMap termTokens) := by
  induction ts with
  | nil => exact List.Sublist.slnil
  | cons t ts ih =>
      cases t with
      | var v =>
          simp only [List.filterMap_cons, termConst, List.flatMap_cons]
          exact ih.trans (List.sublist_append_right _ _)
      | const c =>
          simp only [List.filterMap_cons, termConst, List.flatMap_cons]
          exact List.Sublist.append (List.Sublist.refl _) ih

/-- The constants of an atom, as tokens, are a sublist of the tokens of the atom. -/
theorem atom_sublist (a : Atom ℕ ℕ) :
    List.Sublist ((a.terms.filterMap termConst).flatMap (fun c => Token.const :: numTokens c))
      (atomTokens a) := by
  have h := terms_sublist a.terms
  cases a with
  | eq s t =>
      simp only [Atom.terms, List.flatMap_cons, List.flatMap_nil, List.append_nil] at h
      exact h.cons _
  | ord o s t =>
      simp only [Atom.terms, List.flatMap_cons, List.flatMap_nil, List.append_nil] at h
      exact h.trans (List.sublist_append_right _ _)
  | rel P ts =>
      simp only [Atom.terms] at h
      exact ((h.trans (List.sublist_append_left _ _)).trans
        (List.sublist_append_right _ _)).cons _

/-- The constants of a formula, as tokens, are a sublist of the tokens of the formula. -/
theorem const_sublist (φ : Formula ℕ ℕ) :
    List.Sublist ((constList φ).flatMap (fun c => Token.const :: numTokens c)) (tokens φ) := by
  induction φ with
  | verum => exact List.nil_sublist _
  | atom a => simpa [constList, atomList, tokens] using atom_sublist a
  | neg φ ih => exact ih.cons _
  | and φ ψ ih₁ ih₂ =>
      simp only [constList, atomList, List.flatMap_append] at ih₁ ih₂ ⊢
      exact (ih₁.append ih₂).cons _
  | or φ ψ ih₁ ih₂ =>
      simp only [constList, atomList, List.flatMap_append] at ih₁ ih₂ ⊢
      exact (ih₁.append ih₂).cons _
  | ex v φ ih => exact (ih.cons _).cons _
  | all v φ ih => exact (ih.cons _).cons _
  | exGe n v φ ih =>
      exact (((ih.cons _).trans (List.sublist_append_right _ _))).cons _

/-- A piece of a flattened list is no longer than the flattened list. -/
theorem length_le_flatMap {α β : Type} (g : α → List β) (L : List α) (a : α) (ha : a ∈ L) :
    (g a).length ≤ (L.flatMap g).length := by
  induction L with
  | nil => simp at ha
  | cons b L ih =>
      rw [List.flatMap_cons, List.length_append]
      rcases List.mem_cons.1 ha with rfl | h
      · omega
      · have := ih h
        omega

/-- The length of the table of a guess is at most quadratic in the length of the tokens. -/
theorem length_tableT (φ : Formula ℕ ℕ) (r : ℕ → ℕ) (hr : IsGuess φ r) :
    (tableT φ r).length ≤ (tokens φ).length * (2 * (tokens φ).length + 1) := by
  have hs := (const_sublist φ).length_le
  have hL : (constList φ).length ≤ (tokens φ).length := by
    refine le_trans ?_ hs
    have h' : ∀ L : List ℕ, L.length ≤ (L.flatMap (fun c => Token.const :: numTokens c)).length
        := by
      intro L
      induction L with
      | nil => simp
      | cons c L ih =>
          rw [List.flatMap_cons, List.length_append, List.length_cons, List.length_cons]
          omega
    exact h' _
  have hc : ∀ c ∈ constList φ, (numTokens c).length + 1 ≤ (tokens φ).length := fun c hc =>
    le_trans (by simp) ((length_le_flatMap (fun c => Token.const :: numTokens c) _ c hc).trans hs)
  refine le_trans (length_flatMap_le _ _ (2 * (tokens φ).length + 1) fun c hc' => ?_)
    (Nat.mul_le_mul_right _ hL)
  have h1 := hc c hc'
  have h2 := hc (r c) ((mem_constList φ _).2 (hr c ((mem_constList φ c).1 hc')).1)
  simp only [entryT, numTokens_eq, List.length_append, List.length_singleton] at h1 h2 ⊢
  omega

/-- The bound on the number of guessed bits. -/
noncomputable def bnd : Polynomial ℕ := X * (C 2 * X + C 1)

/-- The bits of the table of a guess are polynomially bounded in the length of the code. -/
theorem run_table (φ : Formula ℕ ℕ) (r : ℕ → ℕ) (hr : IsGuess φ r) :
    ((tableT φ r).flatMap Token.bits).length ≤ bnd.eval (code φ).length := by
  rw [length_bits, code, length_bits]
  simp only [bnd, eval_mul, eval_add, eval_C, eval_X]
  have h := length_tableT φ r hr
  have : 2 * (tokens φ).length + 1 ≤ 2 * (5 * (tokens φ).length) + 1 := by omega
  calc 5 * (tableT φ r).length ≤ 5 * ((tokens φ).length * (2 * (tokens φ).length + 1)) :=
        Nat.mul_le_mul_left _ h
    _ = 5 * (tokens φ).length * (2 * (tokens φ).length + 1) := by ring
    _ ≤ 5 * (tokens φ).length * (2 * (5 * (tokens φ).length) + 1) :=
        Nat.mul_le_mul_left _ this

end StepsOnTokens

end Lax238815Proofs
