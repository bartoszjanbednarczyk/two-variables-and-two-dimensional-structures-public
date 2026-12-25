import Mathlib.Tactic
import Lax238815.Counting
import Lax238815.NonInvariance
import Lax238815.SwapFormulas
import Lax238815.CountingSignatures
import Lax238815.CountingOrderSuccessor
import Lax238815Proofs.CodeFacts
import Lax238815Proofs.ReplacePass

set_option linter.unusedVariables.analyzeTactics true

/-!
# Invariance is decidable for the two-variable fragment with counting

Corollary 4.3: successor-, order-, and order-successor-invariance are decidable for `C²`.
The paper gives the reason in the text before the corollary. The argument for `FO²` works
for `C²` as well: with two fresh constants `c, d`, a sentence `φ` of `C²[{⪯, S}]` is
order-successor-invariant if and only if the sentence `ψ_φ`, again of `C²[{⪯, S}]`, is not
finitely satisfiable. Constants and predicates of arity other than `1` and `2` are
eliminated, and finite satisfiability of `C²` over a linear order and its successor is then
decidable by a theorem of Charatonik and Witkowski.

The paper states the cases of order-invariance and of successor-invariance without proof.
The evident argument: by the paper's definition, these invariances are
order-successor-invariance of a sentence over `{⪯}`, or over `{S}`, which is a sentence over
`{⪯, S}`; so these two problems are the restrictions of the first one to a decidable set of
sentences.
-/

namespace Lax238815Proofs

open Lax434930.PolynomialTime
open Lax238815.Syntax Lax238815.OrderedStructures Lax238815.Invariance
open Lax238815.SentenceCodes Lax238815.PolynomialTime Lax238815.Numbering
open Lax238815.NonInvariance

/-- Paper: "Nothing here is specific to two variables: the argument works for any logic with
equality and constants that is closed under Boolean connectives and under substituting
quantifier-free formulæ for atoms."
The argument is the proof of the theorem on `FO²`: for fresh constants `c, d`, the sentence
`φ` is order-successor-invariant if and only if `ψ_φ` is not finitely satisfiable. The
sentence cites nothing by number; that it rests on this characterisation is a reading.
Paper uses: Lax238815.NonInvariance.non_invariance -/
theorem Counting.step1 (φ : Formula ℕ ℕ)
    (hφ : φ ∈ (C2 {OrdSym.le 1, OrdSym.succ 1} : Set (Formula ℕ ℕ)))
    (c d : ℕ) (hcd : c ≠ d) (hc : c ∉ φ.consts) (hd : d ∉ φ.consts) :
    Invariant φ ↔ ¬ FinSat {OrdSym.le 1, OrdSym.succ 1} (psi c d φ) := by
  exact Lax238815.NonInvariance.non_invariance φ hφ c d hcd hc hd

/-- Paper: "Nothing here is specific to two variables: the argument works for any logic with
equality and constants that is closed under Boolean connectives and under substituting
quantifier-free formulæ for atoms."
The closure properties: `ψ_φ` is built from `φ` and atoms with constants by Boolean
connectives and by substituting the quantifier-free formulæ `θ_⪯` and `θ_S` for atoms, so it
is again a sentence of `C²[{⪯, S}]`. The sentence cites nothing by number; that it rests on
the statement about the replacement is a reading.
Paper uses: Lax238815.SwapFormulas.replace_sentence -/
theorem Counting.step2 (φ : Formula ℕ ℕ)
    (hφ : φ ∈ (C2 {OrdSym.le 1, OrdSym.succ 1} : Set (Formula ℕ ℕ))) (c d : ℕ) :
    psi c d φ ∈ (C2 {OrdSym.le 1, OrdSym.succ 1} : Set (Formula ℕ ℕ)) := by
  have hr := (Lax238815.SwapFormulas.replace_sentence {OrdSym.le 1, OrdSym.succ 1} c d φ).1 hφ
  have h1 : φ.freeVars = ∅ := hφ.1
  have h2 : (Lax238815.SwapFormulas.replace c d φ).freeVars = ∅ := hr.1
  refine ⟨?_, ?_⟩
  · simp [psi, Formula.IsSentence, Formula.freeVars, Formula.succ, Atom.vars, Atom.terms,
      Term.vars, h1, h2]
  · rintro o ⟨s, t, h⟩
    simp only [psi, Formula.atoms, Formula.succ, Set.mem_union, Set.mem_singleton_iff] at h
    rcases h with h | h | h
    · injection h with h
      rw [h]
      exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
    · exact hφ.2 ⟨s, t, h⟩
    · exact hr.2 ⟨s, t, h⟩

/-- Paper: "As in Fact 2.1, we may eliminate constants and predicates of arity other than 1
and 2 (see Corollary A.2)."
Paper uses: Lax238815.CountingSignatures.counting_signatures -/
theorem Counting.step3 :
    ∃ T : Procedure,
      ∀ φ : Formula ℕ ℕ, φ ∈ (C2 {OrdSym.le 1, OrdSym.succ 1} : Set (Formula ℕ ℕ)) →
        (∀ y, T.IsRun (code φ) y →
          ∃ ψ : Formula ℕ ℕ, T.output (code φ) y = code ψ ∧
            ψ ∈ (C2 {OrdSym.le 1, OrdSym.succ 1} : Set (Formula ℕ ℕ)) ∧ ψ.UnaryBinary) ∧
        (FinSat {OrdSym.le 1, OrdSym.succ 1} φ ↔
          ∃ (y : Word) (ψ : Formula ℕ ℕ),
            T.IsRun (code φ) y ∧ T.output (code φ) y = code ψ ∧
              FinSat {OrdSym.le 1, OrdSym.succ 1} ψ) := by
  exact Lax238815.CountingSignatures.counting_signatures {OrdSym.le 1, OrdSym.succ 1}
    (Set.toFinite _)

/-- Paper: "Its finite satisfiability over a linear order and its successor is then
decidable [Charatonik and Witkowski, Thm. 6.20]"
Paper uses: Lax238815.CountingOrderSuccessor.counting_order_successor -/
theorem Counting.step4 (T : Procedure)
    (hT : ∀ φ : Formula ℕ ℕ,
      φ ∈ (C2 {OrdSym.le 1, OrdSym.succ 1} : Set (Formula ℕ ℕ)) →
        (∀ y, T.IsRun (code φ) y →
          ∃ ψ : Formula ℕ ℕ, T.output (code φ) y = code ψ ∧
            ψ ∈ (C2 {OrdSym.le 1, OrdSym.succ 1} : Set (Formula ℕ ℕ)) ∧ ψ.UnaryBinary) ∧
        (FinSat {OrdSym.le 1, OrdSym.succ 1} φ ↔
          ∃ (y : Word) (ψ : Formula ℕ ℕ),
            T.IsRun (code φ) y ∧ T.output (code φ) y = code ψ ∧
              FinSat {OrdSym.le 1, OrdSym.succ 1} ψ)) :
    DecidableSet {φ : Formula ℕ ℕ |
      φ ∈ (C2 {OrdSym.le 1, OrdSym.succ 1} : Set (Formula ℕ ℕ)) ∧
        FinSat {OrdSym.le 1, OrdSym.succ 1} φ} := by
  refine Lax238815Proofs.CodeFacts.decidableSet_sep_of_exists_run T
    (Lax238815Proofs.CodeFacts.decidableSet_C2 (Set.toFinite _))
    Lax238815.CountingOrderSuccessor.counting_order_successor fun φ hφ => ?_
  obtain ⟨ha, hb⟩ := hT φ hφ
  refine hb.trans ⟨?_, ?_⟩
  · rintro ⟨y, ψ, hy, hout, hsat⟩
    obtain ⟨ψ', hout', hC, hU⟩ := ha y hy
    obtain rfl : ψ' = ψ := Lax238815Proofs.CodeFacts.code_injective (hout'.symm.trans hout)
    exact ⟨y, ψ', hy, hout, hC, hU, hsat⟩
  · rintro ⟨y, ψ, hy, hout, _, _, hsat⟩
    exact ⟨y, ψ, hy, hout, hsat⟩

section PsiCode

open Lax238815.SwapFormulas Lax238815Proofs.CodeFacts
open Lax238815Proofs.ReplacePass

attribute [local instance] tokenPrimcodable tokenFinite tokenDecEq

/-! ### The pass of `ReplacePass` is primitive recursive -/

/-- For a fixed pattern, the tokens written are a primitive recursive function of the four
lists. -/
theorem Counting.fill_primrec (pat : List Piece) :
    Primrec fun q : (List Token × List Token) × (List Token × List Token) =>
      fill q.1.1 q.1.2 q.2.1 q.2.2 pat := by
  induction pat with
  | nil => exact Primrec.const []
  | cons x pat ih =>
    rcases x with t | i
    · exact (Primrec.list_cons.comp (Primrec.const t) ih).of_eq fun q => rfl
    · have hsel : Primrec fun q : (List Token × List Token) × (List Token × List Token) =>
          if i = 0 then q.1.1 else if i = 1 then q.1.2 else if i = 2 then q.2.1 else q.2.2 := by
        fin_cases i
        · exact Primrec.fst.comp Primrec.fst
        · exact Primrec.snd.comp Primrec.fst
        · exact Primrec.fst.comp Primrec.snd
        · exact Primrec.snd.comp Primrec.snd
      exact (Primrec.list_append.comp hsel ih).of_eq fun q => rfl

/-- What is written for an atom with a distinguished symbol is a primitive recursive
function of the five lists. -/
theorem Counting.swEmit_primrec :
    Primrec fun q : (List Token × List Token) × (List Token × List Token × List Token) =>
      swEmit q.1.1 q.1.2 q.2.1 q.2.2.1 q.2.2.2 := by
  have hargs : Primrec fun q : (List Token × List Token) ×
      (List Token × List Token × List Token) => (q.1, q.2.2) :=
    Primrec.fst.pair (Primrec.snd.comp Primrec.snd)
  have hN : Primrec fun q : (List Token × List Token) ×
      (List Token × List Token × List Token) => q.2.1 := Primrec.fst.comp Primrec.snd
  have heq : ∀ l : List Token, PrimrecPred fun q : (List Token × List Token) ×
      (List Token × List Token × List Token) => q.2.1 = l := fun l =>
    Primrec.eq.comp hN (Primrec.const l)
  have helse : Primrec fun q : (List Token × List Token) ×
      (List Token × List Token × List Token) => q.2.1 ++ (q.2.2.1 ++ q.2.2.2) :=
    Primrec.list_append.comp hN (Primrec.list_append.comp
      (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
      (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  exact (Primrec.ite (heq _) ((Counting.fill_primrec patLe).comp hargs)
    (Primrec.ite (heq _) ((Counting.fill_primrec patS).comp hargs) helse)).of_eq
      fun q => rfl

/-- The four lists after a token is read are a primitive recursive function of the data. -/
theorem Counting.swUpd_primrec :
    Primrec fun q : (List Token × List Token) × (Fin 5 × (Bufs × Token)) =>
      swUpd q.1.1 q.1.2 q.2.1 q.2.2.1 q.2.2.2 := by
  have hk : Primrec fun q : (List Token × List Token) × (Fin 5 × (Bufs × Token)) =>
      q.2.1 := Primrec.fst.comp Primrec.snd
  have hb : Primrec fun q : (List Token × List Token) × (Fin 5 × (Bufs × Token)) =>
      q.2.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hN : Primrec fun q : (List Token × List Token) × (Fin 5 × (Bufs × Token)) =>
      q.2.2.1.1 := Primrec.fst.comp hb
  have hS : Primrec fun q : (List Token × List Token) × (Fin 5 × (Bufs × Token)) =>
      q.2.2.1.2.1 := Primrec.fst.comp (Primrec.snd.comp hb)
  have hT : Primrec fun q : (List Token × List Token) × (Fin 5 × (Bufs × Token)) =>
      q.2.2.1.2.2.1 := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp hb))
  have hO : Primrec fun q : (List Token × List Token) × (Fin 5 × (Bufs × Token)) =>
      q.2.2.1.2.2.2 := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hb))
  have happ : ∀ {f : (List Token × List Token) × (Fin 5 × (Bufs × Token)) →
      List Token}, Primrec f → Primrec fun q => f q ++ [q.2.2.2] := fun hf =>
    Primrec.list_append.comp hf (Primrec.list_cons.comp
      (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)) (Primrec.const []))
  have heq : ∀ j : Fin 5, PrimrecPred fun q : (List Token × List Token) ×
      (Fin 5 × (Bufs × Token)) => q.2.1 = j := fun j =>
    Primrec.eq.comp hk (Primrec.const j)
  have hnil : Primrec fun _ : (List Token × List Token) × (Fin 5 × (Bufs × Token)) =>
      ([] : List Token) := Primrec.const []
  have hemit : Primrec fun q : (List Token × List Token) × (Fin 5 × (Bufs × Token)) =>
      q.2.2.1.2.2.2 ++ swEmit q.1.1 q.1.2 q.2.2.1.1 q.2.2.1.2.1
        (q.2.2.1.2.2.1 ++ [q.2.2.2]) :=
    Primrec.list_append.comp hO
      (Counting.swEmit_primrec.comp (Primrec.fst.pair (hN.pair (hS.pair (happ hT)))))
  exact (Primrec.ite (heq 0) (hN.pair (hS.pair (hT.pair (happ hO))))
    (Primrec.ite (heq 1) ((happ hN).pair (hS.pair (hT.pair hO)))
      (Primrec.ite (heq 2) (hN.pair ((happ hS).pair (hT.pair hO)))
        (Primrec.ite (heq 3) (hN.pair (hS.pair ((happ hT).pair hO)))
          (hnil.pair (hnil.pair (hnil.pair hemit))))))).of_eq fun q => rfl

/-- The control of the pass is primitive recursive: it is a finite table. -/
theorem Counting.swCtl_primrec : Primrec₂ swCtl :=
  Primrec.dom_finite _

/-- One step of the pass is primitive recursive. -/
theorem Counting.swStep_primrec :
    Primrec₂ fun (p : List Token × List Token) (x : SwState × Token) =>
      swStep p.1 p.2 x.1 x.2 := by
  have hctl : Primrec fun q : (List Token × List Token) × (SwState × Token) =>
      swCtl q.2.1.1 q.2.2 :=
    Counting.swCtl_primrec.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)
  exact ((Primrec.fst.comp hctl).pair (Counting.swUpd_primrec.comp (Primrec.fst.pair
    ((Primrec.snd.comp hctl).pair ((Primrec.snd.comp (Primrec.fst.comp Primrec.snd)).pair
      (Primrec.snd.comp Primrec.snd)))))).of_eq fun q => rfl

/-- The tokens that the pass writes are a primitive recursive function of the two lists for
the constants and of the list of tokens read. -/
theorem Counting.swap_primrec :
    Primrec fun q : (List Token × List Token) × List Token => swap q.1.1 q.1.2 q.2 := by
  have hrun : Primrec fun q : (List Token × List Token) × List Token =>
      swRun q.1.1 q.1.2 (0, [], [], [], []) q.2 :=
    Primrec.list_foldl (f := fun q : (List Token × List Token) × List Token => q.2)
      (g := fun _ => ((0, [], [], [], []) : SwState))
      (h := fun q x => swStep q.1.1 q.1.2 x.1 x.2)
      Primrec.snd (Primrec.const _)
      (Counting.swStep_primrec.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂
  exact Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hrun)))

/-! ### The code of `ψ_φ`, computed primitive recursively -/

/-- The word written for a word `w`: on the code of `φ`, the code of `ψ_φ` for the
constants `2 ^ k - 1` and `2 ^ k`, where `k` is the length of `w`. -/
def Counting.psiCode (w : Word) : Word :=
  ((Token.and :: Token.succ :: Token.one :: Token.stop ::
      (tokC w ++ tokD w)) ++
    (Token.and :: (toks w ++ Token.neg ::
      swap (tokC w) (tokD w) (toks w)))).flatMap Token.bits

/-- The word written is a primitive recursive function of the word read. -/
theorem Counting.psiCode_primrec : Primrec Counting.psiCode := by
  have hmap : ∀ t : Token, Primrec fun w : Word => w.map fun _ => t := fun t =>
    Primrec.list_map Primrec.id (Primrec.const t).to₂
  have hC : Primrec tokC :=
    Primrec.list_cons.comp (Primrec.const Token.const)
      (Primrec.list_append.comp (hmap Token.one) (Primrec.const [Token.stop]))
  have hD : Primrec tokD :=
    Primrec.list_cons.comp (Primrec.const Token.const)
      (Primrec.list_append.comp (hmap Token.zero) (Primrec.const [Token.one, Token.stop]))
  have hsw : Primrec fun w : Word =>
      swap (tokC w) (tokD w) (toks w) :=
    Primrec.comp (f := fun q : (List Token × List Token) × List Token =>
        swap q.1.1 q.1.2 q.2)
      (g := fun w : Word => ((tokC w, tokD w), toks w))
      Counting.swap_primrec ((hC.pair hD).pair toks_primrec)
  have hcons : ∀ (t : Token) {f : Word → List Token}, Primrec f →
      Primrec fun w : Word => t :: f w := fun t _ hf =>
    Primrec.list_cons.comp (Primrec.const t) hf
  have hhead : Primrec fun w : Word => Token.and :: Token.succ :: Token.one :: Token.stop ::
      (tokC w ++ tokD w) :=
    hcons _ (hcons _ (hcons _ (hcons _ (Primrec.list_append.comp hC hD))))
  have hbody : Primrec fun w : Word => Token.and :: (toks w ++ Token.neg ::
      swap (tokC w) (tokD w) (toks w)) :=
    hcons _ (Primrec.list_append.comp toks_primrec (hcons _ hsw))
  have hbits : Primrec₂ fun (_ : Word) (t : Token) => t.bits :=
    (bits_primrec.comp Primrec.snd).to₂
  exact Primrec.list_flatMap (Primrec.list_append.comp hhead hbody) hbits

/-- On the code of a formula `φ`, the word written is the code of `ψ_φ` for the constants
`2 ^ k - 1` and `2 ^ k`, which are distinct and do not occur in `φ`. -/
theorem Counting.psiCode_spec (φ : Formula ℕ ℕ) :
    ∃ c d : ℕ, c ≠ d ∧ c ∉ φ.consts ∧ d ∉ φ.consts ∧
      Counting.psiCode (code φ) = code (psi c d φ) := by
  obtain ⟨hcd, hc, hd⟩ := ReplacePass.fresh_two_pow φ
  refine ⟨2 ^ (code φ).length - 1, 2 ^ (code φ).length, hcd, hc, hd, ?_⟩
  rw [Counting.psiCode, toks_code, tokC_eq, tokD_eq, swap_tokens]
  simp [code, psi, tokens, atomTokens, ordTokens, Formula.succ, numTokens_one]

end PsiCode

/-- Not in the paper: the paper defines `ψ_φ` but does not state that it is computed from
`φ`, nor how the fresh constants are chosen. Some computable function maps the code of every
formula `φ` to the code of `ψ_φ`, formed with two distinct constants that do not occur in
`φ`.
Paper uses: none -/
theorem Counting.psi_computable :
    ∃ f : Word → Word, Computable f ∧
      ∀ φ : Formula ℕ ℕ, ∃ c d : ℕ, c ≠ d ∧ c ∉ φ.consts ∧ d ∉ φ.consts ∧
        f (code φ) = code (psi c d φ) := by
  exact ⟨Counting.psiCode, Counting.psiCode_primrec.to_comp, Counting.psiCode_spec⟩

/--
---
conclusion: Lax238815.Counting.order_successor_invariance
assumptions:
  - Lax238815.NonInvariance.non_invariance
  - Lax238815.SwapFormulas.replace_sentence
  - Lax238815.CountingSignatures.counting_signatures
  - Lax238815.CountingOrderSuccessor.counting_order_successor
---
The argument for `FO²` works for `C²`: a sentence `φ` of `C²[{⪯, S}]` is
order-successor-invariant if and only if `ψ_φ`, a sentence of `C²[{⪯, S}]` computed from `φ`,
is not finitely satisfiable. After the elimination of constants and of predicates of arity
other than `1` and `2`, finite satisfiability of such sentences is decidable by the theorem
of Charatonik and Witkowski.
-/
theorem Counting :
    DecidableSet {φ : Formula ℕ ℕ |
      φ ∈ (C2 {OrdSym.le 1, OrdSym.succ 1} : Set (Formula ℕ ℕ)) ∧ Invariant φ} := by
  -- paper: "Nothing here is specific to two variables: the argument works for any logic with
  -- equality and constants that is closed under Boolean connectives and under substituting
  -- quantifier-free formulæ for atoms."
  -- The argument: for fresh constants c, d, the sentence φ is order-successor-invariant if
  -- and only if ψ_φ is not finitely satisfiable.
  have h1 : ∀ φ : Formula ℕ ℕ, φ ∈ (C2 {OrdSym.le 1, OrdSym.succ 1} : Set (Formula ℕ ℕ)) →
      ∀ c d : ℕ, c ≠ d → c ∉ φ.consts → d ∉ φ.consts →
        (Invariant φ ↔ ¬ FinSat {OrdSym.le 1, OrdSym.succ 1} (psi c d φ)) :=
    fun φ hφ c d hcd hc hd => Lax238815Proofs.Counting.step1 φ hφ c d hcd hc hd
  -- The closure properties: ψ_φ is again a sentence of C²[{⪯, S}].
  have h2 : ∀ φ : Formula ℕ ℕ, φ ∈ (C2 {OrdSym.le 1, OrdSym.succ 1} : Set (Formula ℕ ℕ)) →
      ∀ c d : ℕ, psi c d φ ∈ (C2 {OrdSym.le 1, OrdSym.succ 1} : Set (Formula ℕ ℕ)) :=
    fun φ hφ c d => Lax238815Proofs.Counting.step2 φ hφ c d
  -- paper: "Consider C², which extends FO² by the counting quantifiers ∃^{≥n}."
  -- The sentences of C² with distinguished symbols in O form the set C2 O.
  -- paper: "As in Fact 2.1, we may eliminate constants and predicates of arity other than 1
  -- and 2 (see Corollary A.2)."
  obtain ⟨T, h3⟩ := Lax238815Proofs.Counting.step3
  -- paper: "Its finite satisfiability over a linear order and its successor is then
  -- decidable [Charatonik and Witkowski, Thm. 6.20]"
  have h4 : DecidableSet {χ : Formula ℕ ℕ |
      χ ∈ (C2 {OrdSym.le 1, OrdSym.succ 1} : Set (Formula ℕ ℕ)) ∧
        FinSat {OrdSym.le 1, OrdSym.succ 1} χ} :=
    Lax238815Proofs.Counting.step4 T h3
  -- not in the paper: ψ_φ, with two constants that do not occur in φ, is computed from φ
  obtain ⟨f, hf, hfresh⟩ := Lax238815Proofs.Counting.psi_computable
  -- not in the paper: whether a word is the code of a sentence of C²[{⪯, S}] is decidable
  have hC2 : DecidableSet (C2 {OrdSym.le 1, OrdSym.succ 1} : Set (Formula ℕ ℕ)) :=
    Lax238815Proofs.CodeFacts.decidableSet_C2 (Set.toFinite _)
  -- paper: "so we can answer a question of Bednarczyk and Grange": the sentences that are
  -- not invariant are those whose ψ_φ is finitely satisfiable
  have hnon : DecidableSet {φ : Formula ℕ ℕ |
      φ ∈ (C2 {OrdSym.le 1, OrdSym.succ 1} : Set (Formula ℕ ℕ)) ∧ ¬ Invariant φ} := by
    refine Lax238815Proofs.CodeFacts.decidableSet_sep_of_computable hC2 h4 hf fun φ hφ => ?_
    obtain ⟨c, d, hcd, hc, hd, hcode⟩ := hfresh φ
    rw [hcode, Lax238815Proofs.CodeFacts.mem_problem_code, h1 φ hφ c d hcd hc hd, not_not]
    exact ⟨fun h => ⟨h2 φ hφ c d, h⟩, fun h => h.2⟩
  -- the same clause: the invariant sentences are the other sentences of C²[{⪯, S}]
  refine Lax238815Proofs.CodeFacts.decidableSet_congr (fun φ => ?_)
    (Lax238815Proofs.CodeFacts.decidableSet_diff hC2 hnon)
  exact ⟨fun h => ⟨h.1, not_not.1 fun hn => h.2 ⟨h.1, hn⟩⟩, fun h => ⟨h.1, fun hn => hn.2 h.2⟩⟩

/-- Paper: "Successor-, order-, and order-successor-invariance are decidable for C²."
The case of order-successor-invariance, used for order-invariance as the paper's definition
and its remark that both problems coincide on `S`-free sentences allow; the remark is made
for `FO²`, and its use for `C²` is a reading.
Paper uses: Lax238815.Counting.order_successor_invariance -/
theorem Counting.step5 :
    DecidableSet {φ : Formula ℕ ℕ |
      φ ∈ (C2 {OrdSym.le 1, OrdSym.succ 1} : Set (Formula ℕ ℕ)) ∧ Invariant φ} := by
  exact Lax238815.Counting.order_successor_invariance

/--
---
conclusion: Lax238815.Counting.order_invariance
assumptions:
  - Lax238815.Counting.order_successor_invariance
---
The paper states this without proof.
The evident argument: by the paper's definition, order-invariance is
order-successor-invariance of a sentence in which `S` does not occur (the proof of the theorem
on `FO²` also says that both problems coincide on `S`-free sentences); a sentence of
`C²[{⪯}]` is a sentence of `C²[{⪯, S}]`, so the problem is the restriction of the problem
of order-successor-invariance to the decidable set of the sentences of `C²[{⪯}]`.
-/
theorem Counting.order_invariance :
    DecidableSet {φ : Formula ℕ ℕ |
      φ ∈ (C2 {OrdSym.le 1} : Set (Formula ℕ ℕ)) ∧ Invariant φ} := by
  -- paper: "Successor-, order-, and order-successor-invariance are decidable for C²."
  -- The case of order-successor-invariance:
  have h5 : DecidableSet {φ : Formula ℕ ℕ |
      φ ∈ (C2 {OrdSym.le 1, OrdSym.succ 1} : Set (Formula ℕ ℕ)) ∧ Invariant φ} :=
    Lax238815Proofs.Counting.step5
  -- not in the paper: whether a word is the code of a sentence of C²[{⪯}] is decidable
  have hC2 : DecidableSet (C2 {OrdSym.le 1} : Set (Formula ℕ ℕ)) :=
    Lax238815Proofs.CodeFacts.decidableSet_C2 (Set.toFinite _)
  -- not in the paper: a sentence of C²[{⪯}] is a sentence of C²[{⪯, S}]
  have hsub : ∀ φ : Formula ℕ ℕ, φ ∈ (C2 {OrdSym.le 1} : Set (Formula ℕ ℕ)) →
      φ ∈ (C2 {OrdSym.le 1, OrdSym.succ 1} : Set (Formula ℕ ℕ)) :=
    fun _ hφ => ⟨hφ.1, hφ.2.trans (Set.singleton_subset_iff.2 (Set.mem_insert _ _))⟩
  -- by the paper's definition, order-invariance is order-successor-invariance of a sentence
  -- in which S does not occur
  -- not in the paper: the restriction of a decidable set to a decidable set is decidable
  refine Lax238815Proofs.CodeFacts.decidableSet_congr (fun φ => ?_)
    (Lax238815Proofs.CodeFacts.decidableSet_inter hC2 h5)
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hsub φ h.1, h.2⟩⟩

/-- Paper: "Successor-, order-, and order-successor-invariance are decidable for C²."
The case of order-successor-invariance, used for successor-invariance as the definition
of the paper allows.
Paper uses: Lax238815.Counting.order_successor_invariance -/
theorem Counting.step6 :
    DecidableSet {φ : Formula ℕ ℕ |
      φ ∈ (C2 {OrdSym.le 1, OrdSym.succ 1} : Set (Formula ℕ ℕ)) ∧ Invariant φ} := by
  exact Lax238815.Counting.order_successor_invariance

/--
---
conclusion: Lax238815.Counting.successor_invariance
assumptions:
  - Lax238815.Counting.order_successor_invariance
---
The paper states this without proof.
The evident argument: by the paper's definition, successor-invariance is
order-successor-invariance of a sentence in which `⪯` does not occur; a sentence of
`C²[{S}]` is a sentence of `C²[{⪯, S}]`, so the problem is the restriction of the problem
of order-successor-invariance to the decidable set of the sentences of `C²[{S}]`.
-/
theorem Counting.successor_invariance :
    DecidableSet {φ : Formula ℕ ℕ |
      φ ∈ (C2 {OrdSym.succ 1} : Set (Formula ℕ ℕ)) ∧ Invariant φ} := by
  -- paper: "Successor-, order-, and order-successor-invariance are decidable for C²."
  -- The case of order-successor-invariance:
  have h6 : DecidableSet {φ : Formula ℕ ℕ |
      φ ∈ (C2 {OrdSym.le 1, OrdSym.succ 1} : Set (Formula ℕ ℕ)) ∧ Invariant φ} :=
    Lax238815Proofs.Counting.step6
  -- not in the paper: whether a word is the code of a sentence of C²[{S}] is decidable
  have hC2 : DecidableSet (C2 {OrdSym.succ 1} : Set (Formula ℕ ℕ)) :=
    Lax238815Proofs.CodeFacts.decidableSet_C2 (Set.toFinite _)
  -- not in the paper: a sentence of C²[{S}] is a sentence of C²[{⪯, S}]
  have hsub : ∀ φ : Formula ℕ ℕ, φ ∈ (C2 {OrdSym.succ 1} : Set (Formula ℕ ℕ)) →
      φ ∈ (C2 {OrdSym.le 1, OrdSym.succ 1} : Set (Formula ℕ ℕ)) :=
    fun _ hφ => ⟨hφ.1, hφ.2.trans (Set.singleton_subset_iff.2
      (Set.mem_insert_of_mem _ (Set.mem_singleton _)))⟩
  -- by the paper's definition, successor-invariance is order-successor-invariance of a
  -- sentence in which ⪯ does not occur
  -- not in the paper: the restriction of a decidable set to a decidable set is decidable
  refine Lax238815Proofs.CodeFacts.decidableSet_congr (fun φ => ?_)
    (Lax238815Proofs.CodeFacts.decidableSet_inter hC2 h6)
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hsub φ h.1, h.2⟩⟩

end Lax238815Proofs
