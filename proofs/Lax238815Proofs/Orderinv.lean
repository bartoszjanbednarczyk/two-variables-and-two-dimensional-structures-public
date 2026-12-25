import Lax238815.Orderinv
import Lax238815.NonInvariance
import Lax238815.OrderNonInvariance
import Lax238815.SwapFormulas
import Lax238815.ForcedSuccessor
import Lax238815.OrderInvarianceHardness
import Lax238815Proofs.CodeFacts
import Lax238815Proofs.CodeRecogniser
import Lax238815Proofs.InvarianceReduction
import Lax238815Proofs.NexptimeClosure
import Lax238815Proofs.OrdRenaming
import Lax238815Proofs.PolyTimeClosure
import Lax238815Proofs.PolyTimeIteration
import Lax238815Proofs.ReplacePass
import Lax238815Proofs.SymbolFilters
import Lax238815Proofs.TimeBridge
import Lax238815Proofs.TimeToTiling

set_option linter.unusedVariables.analyzeTactics true

/-!
# Deciding order-invariance and order-successor-invariance

Order-successor-invariance of `FO²[{⪯, S}]`-sentences and order-invariance of
`FO²[{⪯}]`-sentences are `coNExpTime`-complete (Theorem 4.1). The paper reduces non-invariance
to finite satisfiability: for fresh constants `c, d`, a sentence `φ` is
order-successor-invariant if and only if `ψ_φ = S(c, d) ∧ φ ∧ ¬φ[⪯/θ_⪯, S/θ_S]` has no finite
ordered model, the sentence `ψ_φ` has polynomial size, and finite satisfiability of
`FO²[{⪯, S}]` is in `NExpTime`. For order-invariance alone, `S(c, d)` is replaced in `ψ_φ` by
`c ≺ d ∧ ¬∃x (c ≺ x ∧ x ≺ d)`. Hardness is inherited from order-invariance, as both problems
coincide on `S`-free sentences.
-/

namespace Lax238815Proofs

open Lax434930.PolynomialTime
open Lax238815.Syntax Lax238815.Semantics Lax238815.OrderedStructures
open Lax238815.Invariance Lax238815.SwapFormulas
open Lax238815.NonInvariance Lax238815.OrderNonInvariance
open Lax238815.DecisionProblems Lax238815.PolynomialTime Lax238815.SentenceCodes
open Lax238815.BoundedTiling
open Lax238815Proofs.CodeFacts Lax238815Proofs.PolyTimeClosure
open Lax238815Proofs.PolyTimeIteration

/-- Paper: "Let φ ∈ FO²[{⪯, S}], and let c, d be fresh constants. In every ordered structure
with S(c, d), the formulæ θ_⪯ and θ_S define ⪯^{cd} and S^{cd}. By Observation 4.2, φ is thus
order-successor-invariant if and only if ψ_φ := S(c, d) ∧ φ ∧ ¬φ[⪯/θ_⪯, S/θ_S] is not
finitely satisfiable."

The three sentences form a statement of its own, with its own proof; here it is taken for
sentences over the names and constants `ℕ` of the codes.

Paper uses: Lax238815.NonInvariance.non_invariance -/
theorem Orderinv.step1 (φ : Formula ℕ ℕ)
    (hφ : φ ∈ (FO2 {OrdSym.le 1, OrdSym.succ 1} : Set (Formula ℕ ℕ)))
    (c d : ℕ) (hcd : c ≠ d) (hc : c ∉ φ.consts) (hd : d ∉ φ.consts) :
    Invariant φ ↔ ¬ FinSat {OrdSym.le 1, OrdSym.succ 1} (psi c d φ) := by
  exact Lax238815.NonInvariance.non_invariance φ hφ.1 c d hcd hc hd

section PsiCodes

open Lax238815Proofs.PolyTimeBasics
open Lax238815Proofs.CodeRecogniser
open Lax238815Proofs.StepsOnTokens (dec dec_code pt_dec tokFintype)
open Lax238815Proofs.ReplacePass

attribute [local instance] tokenDecEq

/-! ### The pass of `ReplacePass`, with a word as its state -/

attribute [local instance] tokFintype

/-- A letter of the state of the pass: its phase, or a token kept in one of the three lists. -/
abbrev Orderinv.SwLetter := Fin 6 ⊕ (Fin 3 × Token)

/-- A letter written by the pass: a token, or a place for the tokens of `c` (`0`) or of `d`
(`1`). -/
abbrev Orderinv.OutLetter := Token ⊕ Fin 2

/-- The phase written in the first letter of a state. -/
def Orderinv.phaseHead : Option SwLetter → Fin 6
  | some (.inl p) => p
  | _ => 0

/-- The phase written at the front of a state. -/
def Orderinv.phaseOf (u : List SwLetter) : Fin 6 := phaseHead u.head?

/-- The test on a letter of a state whether it is a token of the list `i`. -/
def Orderinv.inBuf (i : Fin 3) : SwLetter → Option Token
  | .inr (j, t) => if j = i then some t else none
  | .inl _ => none

/-- The list `i` of a state. -/
def Orderinv.bufOf (i : Fin 3) (u : List SwLetter) : List Token := u.filterMap (inBuf i)

/-- The list to which a token is added, for the things `1`, `2`, `3` done with it. -/
def Orderinv.bufIdx (k : Fin 5) : Fin 3 := if k = 1 then 0 else if k = 2 then 1 else 2

/-- The state after a token `a` in the phase `p`. -/
def Orderinv.wUpd (a : Token) (p : Fin 6) (u : List SwLetter) : List SwLetter :=
  if (swCtl p a).2 = 4 then [.inl (swCtl p a).1]
  else if (swCtl p a).2 = 0 then .inl (swCtl p a).1 :: u.filter Sum.isRight
  else .inl (swCtl p a).1 :: (u.filter Sum.isRight ++ [.inr (bufIdx (swCtl p a).2, a)])

/-- The state after a token. -/
def Orderinv.wUpdate (a : Token) (u : List SwLetter) : List SwLetter := wUpd a (phaseOf u) u

/-- What is written for the pattern of a replacement, with places for `c` and `d`. -/
def Orderinv.fillW (S T : List Token) : List Piece → List OutLetter
  | [] => []
  | .inl t :: r => .inl t :: fillW S T r
  | .inr i :: r =>
    (if i = 0 then [.inr 0] else if i = 1 then [.inr 1] else if i = 2 then S.map .inl
      else T.map .inl) ++ fillW S T r

/-- What is written for an atom with a distinguished symbol, with places for `c` and `d`. -/
def Orderinv.emitW (N S T : List Token) : List OutLetter :=
  if N = [Token.le, Token.one, Token.stop] then fillW S T patLe
  else if N = [Token.succ, Token.one, Token.stop] then fillW S T patS
  else (N ++ (S ++ T)).map .inl

/-- What is written at a token `a` in the phase `p`. -/
def Orderinv.wEm (a : Token) (p : Fin 6) (u : List SwLetter) : List OutLetter :=
  if (swCtl p a).2 = 0 then [.inl a]
  else if (swCtl p a).2 = 4 then emitW (bufOf 0 u) (bufOf 1 u) (bufOf 2 u ++ [a])
  else []

/-- What is written at a token. -/
def Orderinv.wEmit (a : Token) (u : List SwLetter) : List OutLetter := wEm a (phaseOf u) u

/-- The places for `c` and `d` filled with the lists `C` and `D`. -/
def Orderinv.subst (C D : List Token) (o : List OutLetter) : List Token :=
  o.flatMap fun x => match x with
    | .inl t => [t]
    | .inr i => if i = 0 then C else D

/-- The state of the pass that a state word stands for, with the tokens `out` written. -/
def Orderinv.absOf (u : List SwLetter) (out : List Token) : SwState :=
  (phaseOf u, bufOf 0 u, bufOf 1 u, bufOf 2 u, out)

/-- Filling the places of the empty word. -/
theorem Orderinv.subst_nil (C D : List Token) : subst C D [] = [] := rfl

/-- A token is kept. -/
theorem Orderinv.subst_inl (C D : List Token) (t : Token) : subst C D [.inl t] = [t] := rfl

/-- A place is filled with the tokens of `c` or of `d`. -/
theorem Orderinv.subst_inr (C D : List Token) (i : Fin 2) :
    subst C D [.inr i] = if i = 0 then C else D := by
  simp [subst]

/-- The lists of the empty state are empty. -/
theorem Orderinv.bufOf_nil (i : Fin 3) : bufOf i [] = [] := rfl

/-- Filling the places of two words one after another. -/
theorem Orderinv.subst_append (C D : List Token) (o o' : List OutLetter) :
    subst C D (o ++ o') = subst C D o ++ subst C D o' := List.flatMap_append

/-- A word of tokens without places is kept. -/
theorem Orderinv.subst_map (C D l : List Token) : subst C D (l.map .inl) = l := by
  induction l with
  | nil => rfl
  | cons t l ih => simpa [subst] using ih

/-- Filling the places of what is written for a pattern gives what the pattern writes. -/
theorem Orderinv.subst_fillW (C D S T : List Token) (pat : List Piece) :
    subst C D (fillW S T pat) = fill C D S T pat := by
  induction pat with
  | nil => rfl
  | cons x pat ih =>
    rcases x with t | i
    · simpa [fillW, fill, subst] using ih
    · rw [fillW, fill, subst_append, ih]
      fin_cases i <;> simp [subst_map, subst_inr]

/-- Filling the places of what is written for an atom gives what the pass writes for it. -/
theorem Orderinv.subst_emitW (C D N S T : List Token) :
    subst C D (emitW N S T) = swEmit C D N S T := by
  unfold emitW swEmit
  split_ifs <;> simp [subst_fillW, subst_append, subst_map]

/-- Dropping the phases of a state does not change its lists. -/
theorem Orderinv.bufOf_filter (i : Fin 3) (u : List SwLetter) :
    bufOf i (u.filter Sum.isRight) = bufOf i u := by
  induction u with
  | nil => rfl
  | cons x u ih =>
    rcases x with p | ⟨j, t⟩
    · simp only [List.filter_cons, Sum.isRight_inl, Bool.false_eq_true, if_false]
      simp only [bufOf, List.filterMap_cons, inBuf] at ih ⊢
      exact ih
    · simp only [List.filter_cons, Sum.isRight_inr, if_true]
      simp only [bufOf, List.filterMap_cons] at ih ⊢
      rw [ih]

/-- A phase in front of a state does not change its lists. -/
theorem Orderinv.bufOf_cons_inl (i : Fin 3) (p : Fin 6) (u : List SwLetter) :
    bufOf i (.inl p :: u) = bufOf i u := rfl

/-- The lists of two parts of a state one after another. -/
theorem Orderinv.bufOf_append (i : Fin 3) (u v : List SwLetter) :
    bufOf i (u ++ v) = bufOf i u ++ bufOf i v := List.filterMap_append

/-- The lists of a state of one token. -/
theorem Orderinv.bufOf_single (i j : Fin 3) (t : Token) :
    bufOf i [.inr (j, t)] = if j = i then [t] else [] := by
  by_cases h : j = i <;> simp [bufOf, inBuf, h]

/-- One step of the pass on state words follows one step of the pass. -/
theorem Orderinv.swStep_absOf (C D : List Token) (u : List SwLetter) (out : List Token)
    (a : Token) :
    swStep C D (absOf u out) a = absOf (wUpdate a u) (out ++ subst C D (wEmit a u)) := by
  simp only [swStep, absOf, wUpdate, wEmit, wUpd, wEm]
  generalize swCtl (phaseOf u) a = q
  obtain ⟨p', k⟩ := q
  fin_cases k <;>
    simp [swUpd, phaseOf, phaseHead, bufOf_cons_inl, bufOf_filter, bufOf_append, bufOf_single,
      bufIdx, bufOf_nil, subst_nil, subst_inl, subst_emitW]

/-- The pass on state words follows the pass. -/
theorem Orderinv.swRun_absOf (C D : List Token) (l : List Token) :
    ∀ (u : List SwLetter) (out : List Token),
      swRun C D (absOf u out) l =
        absOf (mapAccum wUpdate wEmit l u []).1
          (out ++ subst C D (mapAccum wUpdate wEmit l u []).2) := by
  induction l with
  | nil => intro u out; simp [swRun, subst]
  | cons a l ih =>
    intro u out
    rw [swRun_cons, swStep_absOf, ih, MapAccum.mapAccum_cons,
      MapAccum.mapAccum_snd _ _ l _ ([] ++ wEmit a u)]
    simp [subst_append, MapAccum.mapAccum_fst]

/-- On the tokens of a formula, the pass on state words writes the tokens of its
replacement, once the places are filled with the tokens of `c` and `d`. -/
theorem Orderinv.subst_mapAccum_tokens (c d : ℕ) (φ : Formula ℕ ℕ) :
    subst (termTokens (.const c)) (termTokens (.const d))
        (mapAccum wUpdate wEmit (tokens φ) [.inl 0] []).2 =
      tokens (replace c d φ) := by
  have h := swRun_absOf (termTokens (.const c)) (termTokens (.const d)) (tokens φ) [.inl 0] []
  have h0 : absOf [.inl 0] [] = (0, [], [], [], []) := rfl
  rw [h0] at h
  rw [← swap_tokens, swap, h]
  rfl


/-! ### The pass is computable in polynomial time -/

/-- The test of the phase of a state is computable in polynomial time. -/
theorem Orderinv.polyTime_phase (p : Fin 6) :
    PolyTime (fun u : List SwLetter => [decide (phaseOf u = p)]) :=
  polyTime_headTest (fun o => decide (phaseHead o = p))

/-- A list of a state is computable in polynomial time. -/
theorem Orderinv.polyTime_bufOf (i : Fin 3) : PolyTime (bufOf i) := polyTime_filterMap _

/-- The state after a token is computable in polynomial time. -/
theorem Orderinv.polyTime_wUpdate (a : Token) : PolyTime (wUpdate a) := by
  refine polyTime_of_eq (polyTime_cases phaseOf polyTime_phase (wUpd a) fun p => ?_)
    fun u => rfl
  unfold wUpd
  split_ifs
  · exact polyTime_const _
  · exact polyTime_cons _ (polyTime_filter _)
  · exact polyTime_cons _ (polyTime_append_const (polyTime_filter _) _)

/-- What is written for a pattern is computable in polynomial time. -/
theorem Orderinv.polyTime_fillW {Γ : Type} [Fintype Γ] {S T : List Γ → List Token}
    (hS : PolyTime S) (hT : PolyTime T) (pat : List Piece) :
    PolyTime (fun u => fillW (S u) (T u) pat) := by
  induction pat with
  | nil => exact polyTime_const []
  | cons x pat ih =>
    rcases x with t | i
    · exact polyTime_cons _ ih
    · refine polyTime_append ?_ ih
      fin_cases i
      · exact polyTime_const _
      · exact polyTime_const _
      · exact polyTime_of_eq (PolyTimeBasics.polyTime_comp hS (polyTime_map Sum.inl)) fun u => by
          simp
      · exact polyTime_of_eq (PolyTimeBasics.polyTime_comp hT (polyTime_map Sum.inl)) fun u => by
          simp

/-- What is written for an atom is computable in polynomial time. -/
theorem Orderinv.polyTime_emitW {Γ : Type} [Fintype Γ] {N S T : List Γ → List Token}
    (hN : PolyTime N) (hS : PolyTime S) (hT : PolyTime T) :
    PolyTime (fun u => emitW (N u) (S u) (T u)) := by
  refine polyTime_of_eq (polyTime_cond
    (polyTime_decide_eq hN (polyTime_const [Token.le, Token.one, Token.stop]))
    (polyTime_fillW hS hT patLe) (polyTime_cond
      (polyTime_decide_eq hN (polyTime_const [Token.succ, Token.one, Token.stop]))
      (polyTime_fillW hS hT patS)
      (PolyTimeBasics.polyTime_comp (polyTime_append hN (polyTime_append hS hT))
        (polyTime_map Sum.inl)))) fun u => ?_
  by_cases h₁ : N u = [Token.le, Token.one, Token.stop]
  · simp [emitW, h₁]
  · by_cases h₂ : N u = [Token.succ, Token.one, Token.stop]
    · simp [emitW, h₂]
    · simp [emitW, h₁, h₂]

/-- What is written at a token is computable in polynomial time. -/
theorem Orderinv.polyTime_wEmit (a : Token) : PolyTime (wEmit a) := by
  refine polyTime_of_eq (polyTime_cases phaseOf polyTime_phase (wEm a) fun p => ?_)
    fun u => rfl
  unfold wEm
  split_ifs
  · exact polyTime_const _
  · exact polyTime_emitW (polyTime_bufOf 0) (polyTime_bufOf 1)
      (polyTime_append_const (polyTime_bufOf 2) _)
  · exact polyTime_const _

/-- A state grows by at most two letters at every token. -/
theorem Orderinv.length_wUpdate (a : Token) (u : List SwLetter) :
    (wUpdate a u).length ≤ u.length + 2 := by
  have h := List.length_filter_le Sum.isRight u
  unfold wUpdate wUpd
  split_ifs <;> simp <;> omega

/-- The pass on state words over the tokens of a word is computable in polynomial time. -/
theorem Orderinv.polyTime_pass :
    PolyTime (fun w => (mapAccum wUpdate wEmit (dec w) [.inl 0] []).2) := by
  obtain ⟨p, hp⟩ := PolyTimeBasics.polyTime_length_le pt_dec
  refine polyTime_mapAccum polyTime_wUpdate polyTime_wEmit pt_dec (polyTime_const _)
    (q := Polynomial.C 1 + Polynomial.C 2 * p) fun w k _ => ?_
  have h := length_foldl_le_add_mul (step := fun a s => wUpdate a s) (c := 2)
    (fun a x => length_wUpdate a x) ((dec w).take k) [.inl 0]
  have h₁ := hp w
  have h₂ : ((dec w).take k).length ≤ (dec w).length := List.length_take_le' _ _
  simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul]
  simp only [List.length_cons, List.length_nil] at h
  nlinarith

/-- Filling the places of a written word with the lists of a parameter. -/
def Orderinv.fillPlace : OutLetter → List (Token ⊕ Token) → List Token
  | .inl t, _ => [t]
  | .inr i, u => if i = 0 then lefts u else rights u

/-- Filling the places with two lists computable in polynomial time is computable in
polynomial time. -/
theorem Orderinv.polyTime_subst {o : Word → List OutLetter} (ho : PolyTime o)
    {C D : Word → List Token} (hC : PolyTime C) (hD : PolyTime D) :
    PolyTime (fun w => subst (C w) (D w) (o w)) := by
  have hh : ∀ x, PolyTime (fillPlace x) := by
    intro x
    rcases x with t | i
    · exact polyTime_const _
    · fin_cases i
      · exact polyTime_filterMap _
      · exact polyTime_filterMap _
  refine polyTime_of_eq (polyTime_flatMap_of_polyTime hh ho (polyTime_tagged hC hD))
    fun w => ?_
  unfold subst
  refine List.flatMap_congr fun x _ => ?_
  rcases x with t | i
  · rfl
  · fin_cases i <;>
      simp [fillPlace, lefts, rights, List.filterMap_append, List.filterMap_map,
        Function.comp_def]

/-- The tokens of the constant `2 ^ k - 1` are computable in polynomial time. -/
theorem Orderinv.polyTime_tokC : PolyTime tokC :=
  polyTime_cons _ (polyTime_append_const (polyTime_map _) _)

/-- The tokens of the constant `2 ^ k` are computable in polynomial time. -/
theorem Orderinv.polyTime_tokD : PolyTime tokD :=
  polyTime_cons _ (polyTime_append_const (polyTime_map _) _)

/-- The tokens of the replacement in a word, for the constants `2 ^ k - 1` and `2 ^ k`. -/
def Orderinv.swW (w : Word) : List Token :=
  subst (tokC w) (tokD w) (mapAccum wUpdate wEmit (dec w) [.inl 0] []).2

/-- The tokens of the replacement are computable in polynomial time. -/
theorem Orderinv.polyTime_swW : PolyTime swW :=
  polyTime_subst polyTime_pass polyTime_tokC polyTime_tokD

/-- On the code of a formula, the tokens of its replacement for the constants `2 ^ k - 1` and
`2 ^ k`, where `k` is the length of the code. -/
theorem Orderinv.swW_code (φ : Formula ℕ ℕ) :
    swW (code φ) = tokens (replace (2 ^ (code φ).length - 1) (2 ^ (code φ).length) φ) := by
  rw [swW, tokC_eq, tokD_eq, dec_code, subst_mapAccum_tokens]

/-! ### Recognising the codes of the sentences of a fragment -/

/-- The options of the stack machine for `FO²`: no counting quantifiers; constants and
predicates of any arity. -/
def Orderinv.optFO : Opts := ⟨false, true, true, true⟩

/-- The pass over the distinguished symbols with a finite state: the phase (`0` outside a
symbol, `1` after its token, `2` after the digit one, `3` otherwise) and whether all symbols so
far were allowed; the successor relations are allowed if `bs` holds. -/
def Orderinv.oStep (bs : Bool) : Fin 4 × Bool → Token → Fin 4 × Bool
  | (_, ok), .le => (1, ok)
  | (_, ok), .succ => (if bs then 1 else 3, ok)
  | (p, ok), .zero => (if p = 0 then 0 else 3, ok)
  | (p, ok), .one => (if p = 0 then 0 else if p = 1 then 2 else 3, ok)
  | (p, ok), .stop => (0, ok && (decide (p = 0) || decide (p = 2)))
  | s, _ => s

/-- The table of the allowed distinguished symbols: `⪯₁`, and `S₁` if `bs` holds. -/
def Orderinv.oTbl (bs : Bool) (x : Bool × List Bool) : Bool :=
  decide (x.2 = [true]) && (bs || !x.1)

/-- The finite state that a state of the pass over the distinguished symbols stands for. -/
def Orderinv.oAbs (bs : Bool) : OrdState → Fin 4 × Bool
  | (none, ok) => (0, ok)
  | (some (k, l), ok) =>
    (if k && !bs then 3 else if l = [] then 1 else if l = [true] then 2 else 3, ok)

/-- One step of the pass with a finite state follows one step of the pass over the
distinguished symbols. -/
theorem Orderinv.oAbs_ordStep (bs : Bool) (s : OrdState) (t : Token) :
    oAbs bs (ordStep (oTbl bs) s t) = oStep bs (oAbs bs s) t := by
  rcases s with ⟨_ | ⟨k, l⟩, ok⟩
  · cases t <;> cases bs <;> simp [ordStep, oAbs, oStep]
  · rcases l with _ | ⟨b, _ | ⟨b', l⟩⟩ <;> cases k <;> cases bs <;> (try cases b) <;>
      cases t <;> simp [ordStep, oAbs, oStep, oTbl]

/-- The pass with a finite state follows the pass over the distinguished symbols. -/
theorem Orderinv.oAbs_ordScan (bs : Bool) (ts : List Token) (s : OrdState) :
    oAbs bs (ordScan (oTbl bs) s ts) = ts.foldl (oStep bs) (oAbs bs s) := by
  induction ts generalizing s with
  | nil => rfl
  | cons t ts ih =>
    rw [List.foldl_cons, ← oAbs_ordStep, ← ih]
    rfl

/-- The finite state records the same success as the state it stands for. -/
theorem Orderinv.oAbs_snd (bs : Bool) (s : OrdState) : (oAbs bs s).2 = s.2 := by
  rcases s with ⟨_ | ⟨k, l⟩, ok⟩ <;> rfl

/-- The distinguished symbols of the fragment: `⪯₁`, and `S₁` if `bs` holds. -/
def Orderinv.Ofr : Bool → Set OrdSym
  | true => {OrdSym.le 1, OrdSym.succ 1}
  | false => {OrdSym.le 1}

/-- The number one is the only number whose binary digits are a single one. -/
theorem Orderinv.bits_eq_true (i : ℕ) : Nat.bits i = [true] ↔ i = 1 := by
  constructor
  · intro h
    have h' : Nat.bits i = Nat.bits 1 := by
      rw [h]
      simp
    exact nat_bits_injective h'
  · rintro rfl
    simp

/-- The table allows exactly the distinguished symbols of the fragment. -/
theorem Orderinv.oTbl_encOrd (bs : Bool) (o : OrdSym) :
    oTbl bs (encOrd o) = true ↔ o ∈ Ofr bs := by
  cases o with
  | le i => cases bs <;> simp [oTbl, encOrd, Ofr, bits_eq_true]
  | succ i => cases bs <;> simp [oTbl, encOrd, Ofr, bits_eq_true]

/-- The pass over the distinguished symbols succeeds on the tokens of a formula exactly if its
distinguished symbols are allowed. -/
theorem Orderinv.oScan_tokens (bs : Bool) (φ : Formula ℕ ℕ) :
    ((tokens φ).foldl (oStep bs) (0, true)).2 = true ↔ φ.ordSyms ⊆ Ofr bs := by
  rw [← ordScan_tokens_iff (oTbl_encOrd bs) φ, ← oAbs_snd bs, oAbs_ordScan]
  rfl

/-- The pass over the distinguished symbols, applied to the tokens of a word, is computable in
polynomial time. -/
theorem Orderinv.polyTime_oScan (bs : Bool) :
    PolyTime (fun w => [((dec w).foldl (oStep bs) (0, true)).2]) :=
  PolyTimeBasics.polyTime_comp pt_dec
    (polyTime_of_eq (polyTime_transduce (oStep bs) (fun _ _ => []) (fun s => [s.2]) (0, true))
      fun l => transduce_silent _ _ _ l)

/-- The test whether a word is the code of a sentence of the fragment: it splits into tokens
that write it back, the stack machine accepts these tokens, and the distinguished symbols are
allowed. -/
def Orderinv.isCode (bs : Bool) (w : Word) : Word :=
  [[decide ((dec w).flatMap Token.bits = w),
    decide ((dec w).foldl (fun acc a => stkStep optFO a acc) [some (Obl.form (false, false))] =
      []),
    ((dec w).foldl (oStep bs) (0, true)).2].all id]

/-- The test is computable in polynomial time. -/
theorem Orderinv.polyTime_isCode (bs : Bool) : PolyTime (isCode bs) :=
  PolyTimeBasics.polyTime_comp
    (polyTime_append (polyTime_decide_eq
      (PolyTimeBasics.polyTime_comp pt_dec (polyTime_flatMap Token.bits)) polyTime_id)
      (polyTime_append (polyTime_stk optFO (false, false)) (polyTime_oScan bs)))
    (polyTime_all id)

/-- The test recognises the codes of the sentences of the fragment. -/
theorem Orderinv.isCode_iff (bs : Bool) (w : Word) :
    isCode bs w = [true] ↔ w ∈ problem (FO2 (Ofr bs)) := by
  simp only [isCode, List.all_cons, List.all_nil, id, Bool.and_true, List.cons.injEq,
    and_true, Bool.and_eq_true, decide_eq_true_eq, foldl_stkStep_eq_nil_iff]
  constructor
  · rintro ⟨hback, ⟨φ, hφ, ht⟩, hord⟩
    rw [ht] at hback hord
    obtain ⟨hs, hc⟩ := good_countingFree_iff.1 hφ
    exact ⟨φ, ⟨⟨hs, (oScan_tokens bs φ).1 hord⟩, hc⟩, hback⟩
  · rintro ⟨φ, ⟨⟨hs, hO⟩, hc⟩, rfl⟩
    rw [dec_code]
    exact ⟨rfl, ⟨φ, good_countingFree_iff.2 ⟨hs, hc⟩, rfl⟩,
      (oScan_tokens bs φ).2 hO⟩

/-! ### The codes of `ψ_φ` and of its variant -/

/-- The sentence `⊤` of `FO²[{⪯, S}]` has a finite ordered model. -/
theorem Orderinv.code_verum_mem :
    code (Formula.verum : Formula ℕ ℕ) ∈ finSatProblem {OrdSym.le 1, OrdSym.succ 1} := by
  have hlin : IsLinOrd (fun _ _ : Unit => True) :=
    ⟨fun _ => trivial, fun _ _ _ _ => rfl, fun _ _ _ _ _ => trivial, fun _ _ => Or.inl trivial⟩
  refine ⟨Formula.verum, ⟨⟨⟨rfl, ?_⟩, trivial⟩, ?_⟩, rfl⟩
  · rintro o ⟨s, t, h⟩
    simp [Formula.atoms] at h
  · refine ⟨Unit, inferInstance, ⟨()⟩,
      ⟨fun _ _ => True, fun _ => (), fun o => match o with
        | .le _ => fun _ _ => True
        | .succ _ => succOf (fun _ _ => True)⟩,
      ⟨fun _ _ => hlin, fun _ _ => ⟨fun _ _ => True, hlin, rfl, fun _ => rfl⟩⟩, fun _ => trivial⟩

/-- The word written for a word `w`: on the code of `φ`, the code of `ψ_φ` for the constants
`2 ^ k - 1` and `2 ^ k`, where `k` is the length of `w`. -/
def Orderinv.psiW (w : Word) : Word :=
  ((Token.and :: Token.succ :: Token.one :: Token.stop :: (tokC w ++ tokD w)) ++
    (Token.and :: (dec w ++ Token.neg :: swW w))).flatMap Token.bits

/-- The rest of the word written after its first tokens is computable in polynomial time. -/
theorem Orderinv.polyTime_body : PolyTime (fun w => Token.and :: (dec w ++ Token.neg :: swW w)) :=
  polyTime_cons _ (polyTime_append pt_dec (polyTime_cons _ polyTime_swW))

/-- The word written is computable in polynomial time. -/
theorem Orderinv.polyTime_psiW : PolyTime psiW :=
  PolyTimeBasics.polyTime_comp (polyTime_append (polyTime_cons _ (polyTime_cons _
    (polyTime_cons _ (polyTime_cons _ (polyTime_append polyTime_tokC polyTime_tokD)))))
    polyTime_body) (polyTime_flatMap Token.bits)

/-- On the code of `φ`, the word written is the code of `ψ_φ`. -/
theorem Orderinv.psiW_code (φ : Formula ℕ ℕ) :
    psiW (code φ) = code (psi (2 ^ (code φ).length - 1) (2 ^ (code φ).length) φ) := by
  rw [psiW, dec_code, swW_code, tokC_eq, tokD_eq]
  simp [code, psi, tokens, atomTokens, ordTokens, Formula.succ, numTokens_one]

/-- The tokens of `s ≺ t` from those of `s` and `t`. -/
def Orderinv.ltTok (S T : List Token) : List Token :=
  Token.and :: ((Token.le :: Token.one :: Token.stop :: (S ++ T)) ++
    Token.neg :: Token.le :: Token.one :: Token.stop :: (T ++ S))

/-- The tokens of `s ≺ t` are computable in polynomial time from those of `s` and `t`. -/
theorem Orderinv.polyTime_ltTok {S T : Word → List Token} (hS : PolyTime S) (hT : PolyTime T) :
    PolyTime (fun w => ltTok (S w) (T w)) :=
  polyTime_cons _ (polyTime_append
    (polyTime_cons _ (polyTime_cons _ (polyTime_cons _ (polyTime_append hS hT))))
    (polyTime_cons _ (polyTime_cons _ (polyTime_cons _ (polyTime_cons _
      (polyTime_append hT hS))))))

/-- The word written for a word `w`: on the code of `φ`, the code of `ψ_φ` with `S(c, d)`
replaced, for the constants `2 ^ k - 1` and `2 ^ k`, where `k` is the length of `w`. -/
def Orderinv.psiOW (w : Word) : Word :=
  ((Token.and :: Token.and :: (ltTok (tokC w) (tokD w) ++ Token.neg :: Token.ex :: Token.x ::
    Token.and :: (ltTok (tokC w) [Token.x] ++ ltTok [Token.x] (tokD w)))) ++
    (Token.and :: (dec w ++ Token.neg :: swW w))).flatMap Token.bits

/-- The word written is computable in polynomial time. -/
theorem Orderinv.polyTime_psiOW : PolyTime psiOW :=
  PolyTimeBasics.polyTime_comp (polyTime_append (polyTime_cons _ (polyTime_cons _
    (polyTime_append (polyTime_ltTok polyTime_tokC polyTime_tokD)
      (polyTime_cons _ (polyTime_cons _ (polyTime_cons _ (polyTime_cons _
        (polyTime_append (polyTime_ltTok polyTime_tokC (polyTime_const _))
          (polyTime_ltTok (polyTime_const _) polyTime_tokD)))))))))
    polyTime_body) (polyTime_flatMap Token.bits)

/-- On the code of `φ`, the word written is the code of `ψ_φ` with `S(c, d)` replaced. -/
theorem Orderinv.psiOW_code (φ : Formula ℕ ℕ) :
    psiOW (code φ) = code (psiOrder (2 ^ (code φ).length - 1) (2 ^ (code φ).length) φ) := by
  rw [psiOW, dec_code, swW_code, tokC_eq, tokD_eq]
  simp [code, psiOrder, neighbours, ltTok, tokens, atomTokens, ordTokens, Formula.lt,
    Formula.le, numTokens_one, termTokens, varToken, Term.x]

end PsiCodes

/-- Paper: "As ψ_φ has polynomial size"

For the problems, which are sets of binary words, this is read as follows: a function
computable in polynomial time sends the code of every sentence `φ` of `FO²[{⪯, S}]` to the
code of `ψ_φ`, for constants `c, d` that are fresh for `φ`. Computability in polynomial time
implies polynomial size, so the size bound of the replacement is not used.
Not in the paper: the last clause. A word that is not the code of such a sentence is a
no-instance of the invariance problem, so the function sends it to a yes-instance of the
finite satisfiability problem.

Paper uses: none -/
theorem Orderinv.step2 :
    ∃ f : Word → Word, PolyTime f ∧
      (∀ φ : Formula ℕ ℕ, φ ∈ (FO2 {OrdSym.le 1, OrdSym.succ 1} : Set (Formula ℕ ℕ)) →
        ∃ c d : ℕ, c ≠ d ∧ c ∉ φ.consts ∧ d ∉ φ.consts ∧
          f (code φ) = code (psi c d φ)) ∧
      ∀ w : Word, w ∉ problem (FO2 {OrdSym.le 1, OrdSym.succ 1}) →
        f w ∈ finSatProblem {OrdSym.le 1, OrdSym.succ 1} := by
  refine ⟨fun w => if isCode true w = [true] then psiW w else code .verum,
    polyTime_cond (polyTime_isCode true) polyTime_psiW
      (PolyTimeBasics.polyTime_const _), fun φ hφ => ?_, fun w hw => ?_⟩
  · have hc : isCode true (code φ) = [true] := (isCode_iff true _).2 ⟨φ, hφ, rfl⟩
    obtain ⟨hcd, hc', hd'⟩ := ReplacePass.fresh_two_pow φ
    refine ⟨_, _, hcd, hc', hd', ?_⟩
    simp only [hc, if_true]
    exact psiW_code φ
  · have hc : isCode true w ≠ [true] := fun h => hw ((isCode_iff true w).1 h)
    simp only [hc, if_false]
    exact code_verum_mem

/-- Paper: "and finite satisfiability of FO²[{⪯, S}] is in NExpTime [ZeumeH16, Thm. 3], also
with constants (by Fact 2.1, or by Theorem 3.1 and the observation closing Section 3)"

Of these justifications the last is followed: [ZeumeH16, Thm. 3] is not a statement of the
paper, and the route by Fact 2.1 extends that result. The observation closing Section 3 states
the consequence of Theorem 3.1 that is used here: finite satisfiability of `FO²[{⪯, S}]`, with
constants and predicates of any arity, is `NExpTime`-complete.

Paper uses: Lax238815.ForcedSuccessor.one_order_succ_complete -/
theorem Orderinv.step3 : finSatProblem {OrdSym.le 1, OrdSym.succ 1} ∈ NEXPTIME := by
  exact Lax238815.ForcedSuccessor.one_order_succ_complete.1

/-- Not in the paper: the proof takes for granted that `ψ_φ` is again a sentence of
`FO²[{⪯, S}]`. It is one because the replacement of the atoms yields an `FO²`-sentence.

Paper uses: Lax238815.SwapFormulas.replace_sentence -/
theorem Orderinv.psi_mem (φ : Formula ℕ ℕ)
    (hφ : φ ∈ (FO2 {OrdSym.le 1, OrdSym.succ 1} : Set (Formula ℕ ℕ))) (c d : ℕ) :
    psi c d φ ∈ (FO2 {OrdSym.le 1, OrdSym.succ 1} : Set (Formula ℕ ℕ)) := by
  have hr := (Lax238815.SwapFormulas.replace_sentence {OrdSym.le 1, OrdSym.succ 1} c d φ).2 hφ
  have h1 : φ.freeVars = ∅ := hφ.1.1
  have h2 : (replace c d φ).freeVars = ∅ := hr.1.1
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · change (psi c d φ).freeVars = ∅
    simp [psi, Formula.freeVars, Formula.succ, Atom.vars, Atom.terms, Term.vars, h1, h2]
  · rintro o ⟨s, t, h⟩
    simp only [psi, Formula.succ, Formula.atoms, Set.mem_union, Set.mem_singleton_iff,
      Atom.ord.injEq] at h
    rcases h with h | h | h
    · exact Or.inr h.1
    · exact hφ.1.2 ⟨s, t, h⟩
    · exact hr.1.2 ⟨s, t, h⟩
  · exact ⟨trivial, hφ.2, hr.2⟩

/-- Not in the paper: the paper takes for granted that `NExpTime` is closed under
polynomial-time reductions.

Paper uses: none -/
theorem Orderinv.nexptime_of_reduces {A B : Language}
    (hAB : Reduces A B) (hB : B ∈ NEXPTIME) : A ∈ NEXPTIME := by
  exact NexptimeClosure.mem_NEXPTIME_of_reduces hAB hB

/-- Paper: "For order-invariance alone, S is unnecessary: replace S(c, d) in ψ_φ by
c ≺ d ∧ ¬∃x (c ≺ x ∧ x ≺ d)."

The sentence is a statement of its own: a sentence `φ` over `{⪯}` is order-invariant if and
only if `ψ_φ`, with `S(c, d)` replaced, has no finite model that is ordered with respect to
`{⪯}`. Here it is taken for sentences over the names and constants `ℕ` of the codes.

Paper uses: Lax238815.OrderNonInvariance.order_non_invariance -/
theorem Orderinv.step4 (φ : Formula ℕ ℕ)
    (hφ : φ ∈ (FO2 {OrdSym.le 1} : Set (Formula ℕ ℕ)))
    (c d : ℕ) (hcd : c ≠ d) (hc : c ∉ φ.consts) (hd : d ∉ φ.consts) :
    Invariant φ ↔ ¬ FinSat {OrdSym.le 1} (psiOrder c d φ) := by
  exact Lax238815.OrderNonInvariance.order_non_invariance φ hφ.1 c d hcd hc hd

/-- Not in the paper: the paper does not repeat for `ψ_φ` with `S(c, d)` replaced that it has
polynomial size. As for `ψ_φ`, this is read as follows: a function computable in polynomial
time sends the code of every sentence `φ` of `FO²[{⪯}]` to the code of the modified `ψ_φ`,
for constants `c, d` that are fresh for `φ`, and every word that is not the code of such a
sentence to a yes-instance of the finite satisfiability problem.

Paper uses: none -/
theorem Orderinv.psiOrder_polyTime :
    ∃ f : Word → Word, PolyTime f ∧
      (∀ φ : Formula ℕ ℕ, φ ∈ (FO2 {OrdSym.le 1} : Set (Formula ℕ ℕ)) →
        ∃ c d : ℕ, c ≠ d ∧ c ∉ φ.consts ∧ d ∉ φ.consts ∧
          f (code φ) = code (psiOrder c d φ)) ∧
      ∀ w : Word, w ∉ problem (FO2 {OrdSym.le 1}) →
        f w ∈ finSatProblem {OrdSym.le 1, OrdSym.succ 1} := by
  refine ⟨fun w => if isCode false w = [true] then psiOW w else code .verum,
    polyTime_cond (polyTime_isCode false) polyTime_psiOW
      (PolyTimeBasics.polyTime_const _), fun φ hφ => ?_, fun w hw => ?_⟩
  · have hc : isCode false (code φ) = [true] := (isCode_iff false _).2 ⟨φ, hφ, rfl⟩
    obtain ⟨hcd, hc', hd'⟩ := ReplacePass.fresh_two_pow φ
    refine ⟨_, _, hcd, hc', hd', ?_⟩
    simp only [hc, if_true]
    exact psiOW_code φ
  · have hc : isCode false w ≠ [true] := fun h => hw ((isCode_iff false w).1 h)
    simp only [hc, if_false]
    exact code_verum_mem

/-- Not in the paper: the proof takes for granted that `ψ_φ` with `S(c, d)` replaced is a
sentence of `FO²[{⪯}]`. It is one because the replacement of the atoms yields an
`FO²`-sentence.

Paper uses: Lax238815.SwapFormulas.replace_sentence -/
theorem Orderinv.psiOrder_mem (φ : Formula ℕ ℕ)
    (hφ : φ ∈ (FO2 {OrdSym.le 1} : Set (Formula ℕ ℕ))) (c d : ℕ) :
    psiOrder c d φ ∈ (FO2 {OrdSym.le 1} : Set (Formula ℕ ℕ)) := by
  have hr := (Lax238815.SwapFormulas.replace_sentence {OrdSym.le 1} c d φ).2 hφ
  have h1 : φ.freeVars = ∅ := hφ.1.1
  have h2 : (replace c d φ).freeVars = ∅ := hr.1.1
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · change (psiOrder c d φ).freeVars = ∅
    ext v
    cases v <;>
      simp [psiOrder, neighbours, Formula.freeVars, Formula.lt, Formula.le, Atom.vars,
        Atom.terms, Term.vars, Term.x, h1, h2]
  · rintro o ⟨s, t, h⟩
    simp only [psiOrder, neighbours, Formula.lt, Formula.le, Formula.atoms, Set.mem_union,
      Set.mem_singleton_iff, Atom.ord.injEq] at h
    rcases h with (((h | h) | (h | h) | (h | h)) | h | h)
    · exact h.1
    · exact h.1
    · exact h.1
    · exact h.1
    · exact h.1
    · exact h.1
    · exact hφ.1.2 ⟨s, t, h⟩
    · exact hr.1.2 ⟨s, t, h⟩
  · exact ⟨⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩, hφ.2, hr.2⟩

/-- Not in the paper: the upper bound for sentences without `S` is taken from the one for
`FO²[{⪯, S}]`. A sentence of `FO²[{⪯}]` is a sentence of `FO²[{⪯, S}]`, and it has a finite
model that is ordered with respect to `{⪯}` if and only if it has one that is ordered with
respect to `{⪯, S}`: interpret `S` as the successor of `⪯`.

Paper uses: none -/
theorem Orderinv.finSat_succ_free (ψ : Formula ℕ ℕ)
    (hψ : ψ ∈ (FO2 {OrdSym.le 1} : Set (Formula ℕ ℕ))) :
    ψ ∈ (FO2 {OrdSym.le 1, OrdSym.succ 1} : Set (Formula ℕ ℕ)) ∧
      (FinSat {OrdSym.le 1} ψ ↔ FinSat {OrdSym.le 1, OrdSym.succ 1} ψ) := by
  have hO : ({OrdSym.le 1} : Set OrdSym) ⊆ {OrdSym.le 1, OrdSym.succ 1} := by simp
  exact ⟨SymbolFilters.fo2_mono hO hψ, SymbolFilters.finSat_iff_of_subset hO hψ.1.2⟩

/-- Paper: "Hardness is inherited from order-invariance [BednarczykG25, Thm. 3.2],"

Paper uses: Lax238815.OrderInvarianceHardness.order_invariance_hardness -/
theorem Orderinv.step5 : Hard coNEXPTIME (invarianceProblem {OrdSym.le 1}) := by
  exact Lax238815.OrderInvarianceHardness.order_invariance_hardness

/-- Paper: "as both problems coincide on S-free sentences."

The `S`-free sentences of `FO²[{⪯, S}]` are the sentences of `FO²[{⪯}]`. The code of such a
sentence is a yes-instance of the problem of order-invariance if and only if it is a
yes-instance of the problem of order-successor-invariance.

Paper uses: none -/
theorem Orderinv.step6 (φ : Formula ℕ ℕ)
    (hφ : φ ∈ (FO2 {OrdSym.le 1} : Set (Formula ℕ ℕ))) :
    code φ ∈ invarianceProblem {OrdSym.le 1} ↔
      code φ ∈ invarianceProblem {OrdSym.le 1, OrdSym.succ 1} := by
  rw [invarianceProblem, invarianceProblem, mem_problem_code, mem_problem_code]
  exact ⟨fun h => ⟨SymbolFilters.fo2_mono (by simp) hφ, h.2⟩, fun h => ⟨hφ, h.2⟩⟩

/-- Not in the paper: the problems are sets of words, and the code of a sentence in which `S`
occurs is a no-instance of the problem of order-invariance, while it may be a yes-instance of
the problem of order-successor-invariance. So the reduction between the two problems is not
the identity: a function computable in polynomial time fixes the codes of the sentences of
`FO²[{⪯}]` and sends every other word to a word that is not the code of a sentence of
`FO²[{⪯, S}]`.

Paper uses: none -/
theorem Orderinv.succ_free_filter :
    ∃ g : Word → Word, PolyTime g ∧
      (∀ φ : Formula ℕ ℕ, φ ∈ (FO2 {OrdSym.le 1} : Set (Formula ℕ ℕ)) → g (code φ) = code φ) ∧
      ∀ w : Word, w ∉ problem (FO2 {OrdSym.le 1}) →
        g w ∉ problem (FO2 {OrdSym.le 1, OrdSym.succ 1}) := by
  open OrdRenaming in
  refine ⟨widen false true, polyTime_widen false true, fun φ hφ => ?_, fun w hw hgw => hw ?_⟩
  · have hidx : ∀ o ∈ φ.ordSyms, idx o ≠ 0 := by
      intro o ho
      have ho' : o = OrdSym.le 1 := hφ.1.2 ho
      subst ho'
      simp [idx]
    have hself : ren (up false true) φ = φ := ren_eq_self _ φ fun o ho => by
      have ho' : o = OrdSym.le 1 := hφ.1.2 ho
      subst ho'
      simp [up, dbl]
    rw [code, widen_bits, ins_tokens false true φ hidx, hself]
  · obtain ⟨χ, hχ, hcode⟩ := hgw
    obtain ⟨T₀, hw₀, hT₀⟩ := tokens_of_widen false true w (tokens χ) hcode.symm
    have hstrip : T₀ = tokens (ren (down false true) χ) := by
      have h := strip_tokens false true χ []
      rw [List.append_nil, ← hT₀, strip_ins] at h
      simpa [strip] using h
    have hidx : ∀ o ∈ (ren (down false true) χ).ordSyms, idx o ≠ 0 := by
      intro o ho
      rw [ordSyms_ren] at ho
      obtain ⟨o', ho', rfl⟩ := ho
      rcases hχ.1.2 ho' with rfl | rfl <;> simp [down, hlv, idx]
    have hup : ren (up false true) (ren (down false true) χ) = χ := by
      apply tokens_injective
      rw [← ins_tokens false true _ hidx, ← hstrip, hT₀]
    have hsyms : (ren (down false true) χ).ordSyms ⊆ {OrdSym.le 1} := by
      intro o ho
      have ho' : up false true o ∈ (ren (up false true) (ren (down false true) χ)).ordSyms := by
        rw [ordSyms_ren]
        exact ⟨o, ho, rfl⟩
      rw [hup] at ho'
      rcases hχ.1.2 ho' with h | h
      · cases o with
        | le i =>
          have hi : i = 1 := by simpa [up, dbl] using h
          rw [hi]
          rfl
        | succ i => simp [up] at h
      · cases o with
        | le i => simp [up] at h
        | succ i =>
          simp only [up, dbl, if_true, Set.mem_singleton_iff, OrdSym.succ.injEq] at h
          omega
    refine ⟨ren (down false true) χ, ⟨⟨?_, hsyms⟩, (countingFree_ren _ _).2 hχ.2⟩, ?_⟩
    · change (ren (down false true) χ).freeVars = ∅
      rw [freeVars_ren]
      exact hχ.1.1
    · rw [hw₀, hstrip]
      rfl

/--
---
conclusion: Lax238815.Orderinv.order_successor_invariance
assumptions:
  - Lax238815.NonInvariance.non_invariance
  - Lax238815.SwapFormulas.replace_sentence
  - Lax238815.ForcedSuccessor.one_order_succ_complete
  - Lax238815.OrderInvarianceHardness.order_invariance_hardness
---
Upper bound: for fresh constants `c, d`, a sentence `φ` is order-successor-invariant if and
only if `ψ_φ` is not finitely satisfiable; `ψ_φ` has polynomial size (read: its code is
computable from the code of `φ` in polynomial time), and finite satisfiability of
`FO²[{⪯, S}]` is in `NExpTime`. Hardness is inherited from order-invariance, as both problems
coincide on `S`-free sentences.
-/
theorem Orderinv :
    Complete coNEXPTIME (invarianceProblem {OrdSym.le 1, OrdSym.succ 1}) := by
  -- paper: "Let φ ∈ FO²[{⪯, S}], and let c, d be fresh constants. In every ordered structure
  -- with S(c, d), the formulæ θ_⪯ and θ_S define ⪯^{cd} and S^{cd}. By Observation 4.2, φ is
  -- thus order-successor-invariant if and only if ψ_φ := S(c, d) ∧ φ ∧ ¬φ[⪯/θ_⪯, S/θ_S] is
  -- not finitely satisfiable."
  have hinv : ∀ φ : Formula ℕ ℕ,
      φ ∈ (FO2 {OrdSym.le 1, OrdSym.succ 1} : Set (Formula ℕ ℕ)) →
      ∀ c d : ℕ, c ≠ d → c ∉ φ.consts → d ∉ φ.consts →
        (Invariant φ ↔ ¬ FinSat {OrdSym.le 1, OrdSym.succ 1} (psi c d φ)) :=
    Lax238815Proofs.Orderinv.step1
  -- paper: "As ψ_φ has polynomial size"
  obtain ⟨f, hf, hcode, hother⟩ := Lax238815Proofs.Orderinv.step2
  -- paper: "and finite satisfiability of FO²[{⪯, S}] is in NExpTime [ZeumeH16, Thm. 3], also
  -- with constants (by Fact 2.1, or by Theorem 3.1 and the observation closing Section 3),"
  have hsat : finSatProblem {OrdSym.le 1, OrdSym.succ 1} ∈ NEXPTIME :=
    Lax238815Proofs.Orderinv.step3
  -- not in the paper: `ψ_φ` is a sentence of `FO²[{⪯, S}]`
  have hmem : ∀ φ : Formula ℕ ℕ,
      φ ∈ (FO2 {OrdSym.le 1, OrdSym.succ 1} : Set (Formula ℕ ℕ)) → ∀ c d : ℕ,
        psi c d φ ∈ (FO2 {OrdSym.le 1, OrdSym.succ 1} : Set (Formula ℕ ℕ)) :=
    Lax238815Proofs.Orderinv.psi_mem
  -- paper: "We reduce non-invariance to finite satisfiability of FO² with a single linear
  -- order and its successor" (the sentence stands before the proof)
  have hred : Reduces (invarianceProblem {OrdSym.le 1, OrdSym.succ 1})ᶜ
      (finSatProblem {OrdSym.le 1, OrdSym.succ 1}) := by
    refine ⟨f, hf, fun w => ?_⟩
    by_cases hw : w ∈ problem (FO2 {OrdSym.le 1, OrdSym.succ 1})
    · -- `w` is the code of a sentence `φ` of `FO²[{⪯, S}]`
      obtain ⟨φ, rfl, hφ⟩ := mem_problem_iff.mp hw
      obtain ⟨c, d, hcd, hc, hd, hfw⟩ := hcode φ hφ
      rw [hfw, Set.mem_compl_iff, invarianceProblem, finSatProblem, mem_problem_code,
        mem_problem_code]
      constructor
      · intro hn
        exact ⟨hmem φ hφ c d,
          not_not.mp fun hs => hn ⟨hφ, (hinv φ hφ c d hcd hc hd).mpr hs⟩⟩
      · rintro ⟨-, hs⟩ ⟨-, hi⟩
        exact (hinv φ hφ c d hcd hc hd).mp hi hs
    · -- not in the paper: a word that is not the code of a sentence of `FO²[{⪯, S}]` is a
      -- no-instance of the invariance problem
      have hno : w ∉ invarianceProblem {OrdSym.le 1, OrdSym.succ 1} :=
        fun ⟨φ, hφ, e⟩ => hw ⟨φ, hφ.1, e⟩
      exact ⟨fun _ => hother w hw, fun _ => hno⟩
  -- paper: "the upper bound follows."
  -- not in the paper: `NExpTime` is closed under polynomial-time reductions
  have hupper : invarianceProblem {OrdSym.le 1, OrdSym.succ 1} ∈ coNEXPTIME :=
    Lax238815Proofs.Orderinv.nexptime_of_reduces hred hsat
  -- paper: "Hardness is inherited from order-invariance [BednarczykG25, Thm. 3.2],"
  have hhard₀ : Hard coNEXPTIME (invarianceProblem {OrdSym.le 1}) :=
    Lax238815Proofs.Orderinv.step5
  -- paper: "as both problems coincide on S-free sentences."
  have hcoin : ∀ φ : Formula ℕ ℕ, φ ∈ (FO2 {OrdSym.le 1} : Set (Formula ℕ ℕ)) →
      (code φ ∈ invarianceProblem {OrdSym.le 1} ↔
        code φ ∈ invarianceProblem {OrdSym.le 1, OrdSym.succ 1}) :=
    Lax238815Proofs.Orderinv.step6
  -- not in the paper: the codes of the sentences in which `S` occurs are sent to
  -- no-instances, which gives a reduction of the first problem to the second
  obtain ⟨g, hg, hgcode, hgother⟩ := Lax238815Proofs.Orderinv.succ_free_filter
  have hred' : Reduces (invarianceProblem {OrdSym.le 1})
      (invarianceProblem {OrdSym.le 1, OrdSym.succ 1}) := by
    refine ⟨g, hg, fun w => ?_⟩
    by_cases hw : w ∈ problem (FO2 {OrdSym.le 1})
    · -- `w` is the code of an `S`-free sentence `φ`
      obtain ⟨φ, rfl, hφ⟩ := mem_problem_iff.mp hw
      rw [hgcode φ hφ]
      exact hcoin φ hφ
    · -- every other word is a no-instance of both problems, before and after `g`
      have hno : w ∉ invarianceProblem {OrdSym.le 1} :=
        fun ⟨φ, hφ, e⟩ => hw ⟨φ, hφ.1, e⟩
      have hno' : g w ∉ invarianceProblem {OrdSym.le 1, OrdSym.succ 1} :=
        fun ⟨φ, hφ, e⟩ => hgother w hw ⟨φ, hφ.1, e⟩
      exact ⟨fun h => absurd h hno, fun h => absurd h hno'⟩
  -- hardness for `coNExpTime` transfers along the reduction `hred'`
  have hhard : Hard coNEXPTIME (invarianceProblem {OrdSym.le 1, OrdSym.succ 1}) :=
    Lax238815Proofs.PolyTimeClosure.Hard.of_reduces hhard₀ hred'
  exact ⟨hupper, hhard⟩

/--
---
conclusion: Lax238815.Orderinv.order_invariance
assumptions:
  - Lax238815.OrderNonInvariance.order_non_invariance
  - Lax238815.SwapFormulas.replace_sentence
  - Lax238815.ForcedSuccessor.one_order_succ_complete
  - Lax238815.OrderInvarianceHardness.order_invariance_hardness
---
Upper bound: as for order-successor-invariance, with `S(c, d)` replaced in `ψ_φ` by
`c ≺ d ∧ ¬∃x (c ≺ x ∧ x ≺ d)`; the paper does not repeat the rest of the argument for the
modified sentence. Hardness is the hardness of order-invariance that the paper cites.
-/
theorem Orderinv.order_invariance :
    Complete coNEXPTIME (invarianceProblem {OrdSym.le 1}) := by
  -- paper: "For order-invariance alone, S is unnecessary: replace S(c, d) in ψ_φ by
  -- c ≺ d ∧ ¬∃x (c ≺ x ∧ x ≺ d)."
  have hinv : ∀ φ : Formula ℕ ℕ, φ ∈ (FO2 {OrdSym.le 1} : Set (Formula ℕ ℕ)) →
      ∀ c d : ℕ, c ≠ d → c ∉ φ.consts → d ∉ φ.consts →
        (Invariant φ ↔ ¬ FinSat {OrdSym.le 1} (psiOrder c d φ)) :=
    Lax238815Proofs.Orderinv.step4
  -- not in the paper: the upper bound then follows as for `ψ_φ`; the modified sentence is
  -- computable from `φ` in polynomial time
  obtain ⟨f, hf, hcode, hother⟩ := Lax238815Proofs.Orderinv.psiOrder_polyTime
  -- paper: "finite satisfiability of FO²[{⪯, S}] is in NExpTime [ZeumeH16, Thm. 3], also with
  -- constants (by Fact 2.1, or by Theorem 3.1 and the observation closing Section 3)"
  have hsat : finSatProblem {OrdSym.le 1, OrdSym.succ 1} ∈ NEXPTIME :=
    Lax238815Proofs.Orderinv.step3
  -- not in the paper: the modified sentence is a sentence of `FO²[{⪯}]`
  have hmem : ∀ φ : Formula ℕ ℕ, φ ∈ (FO2 {OrdSym.le 1} : Set (Formula ℕ ℕ)) → ∀ c d : ℕ,
      psiOrder c d φ ∈ (FO2 {OrdSym.le 1} : Set (Formula ℕ ℕ)) :=
    Lax238815Proofs.Orderinv.psiOrder_mem
  -- not in the paper: a sentence without `S` is a sentence of `FO²[{⪯, S}]`, with the same
  -- finite satisfiability
  have hfree : ∀ ψ : Formula ℕ ℕ, ψ ∈ (FO2 {OrdSym.le 1} : Set (Formula ℕ ℕ)) →
      ψ ∈ (FO2 {OrdSym.le 1, OrdSym.succ 1} : Set (Formula ℕ ℕ)) ∧
        (FinSat {OrdSym.le 1} ψ ↔ FinSat {OrdSym.le 1, OrdSym.succ 1} ψ) :=
    Lax238815Proofs.Orderinv.finSat_succ_free
  -- not in the paper: so the map from `φ` to the modified sentence reduces the complement of
  -- the problem of order-invariance to the finite satisfiability problem
  have hred : Reduces (invarianceProblem {OrdSym.le 1})ᶜ
      (finSatProblem {OrdSym.le 1, OrdSym.succ 1}) := by
    refine ⟨f, hf, fun w => ?_⟩
    by_cases hw : w ∈ problem (FO2 {OrdSym.le 1})
    · -- `w` is the code of a sentence `φ` of `FO²[{⪯}]`
      obtain ⟨φ, rfl, hφ⟩ := mem_problem_iff.mp hw
      obtain ⟨c, d, hcd, hc, hd, hfw⟩ := hcode φ hφ
      have hψ := hfree (psiOrder c d φ) (hmem φ hφ c d)
      rw [hfw, Set.mem_compl_iff, invarianceProblem, finSatProblem, mem_problem_code,
        mem_problem_code]
      constructor
      · intro hn
        exact ⟨hψ.1, hψ.2.mp
          (not_not.mp fun hs => hn ⟨hφ, (hinv φ hφ c d hcd hc hd).mpr hs⟩)⟩
      · rintro ⟨-, hs⟩ ⟨-, hi⟩
        exact (hinv φ hφ c d hcd hc hd).mp hi (hψ.2.mpr hs)
    · -- not in the paper: a word that is not the code of a sentence of `FO²[{⪯}]` is a
      -- no-instance of the problem of order-invariance
      have hno : w ∉ invarianceProblem {OrdSym.le 1} :=
        fun ⟨φ, hφ, e⟩ => hw ⟨φ, hφ.1, e⟩
      exact ⟨fun _ => hother w hw, fun _ => hno⟩
  -- not in the paper: `NExpTime` is closed under polynomial-time reductions
  have hupper : invarianceProblem {OrdSym.le 1} ∈ coNEXPTIME :=
    Lax238815Proofs.Orderinv.nexptime_of_reduces hred hsat
  -- paper: "Hardness is inherited from order-invariance [BednarczykG25, Thm. 3.2],"
  have hhard : Hard coNEXPTIME (invarianceProblem {OrdSym.le 1}) :=
    Lax238815Proofs.Orderinv.step5
  exact ⟨hupper, hhard⟩

end Lax238815Proofs
