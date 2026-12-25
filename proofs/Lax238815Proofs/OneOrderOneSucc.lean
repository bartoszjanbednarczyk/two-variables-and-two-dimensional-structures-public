import Lax238815.OneOrderOneSucc
import Lax238815.TwoVariableHardness
import Lax238815.Scott
import Lax238815.ExpModel
import Lax238815.ThreeConditions
import Lax238815Proofs.CodeFacts
import Lax238815Proofs.TimeBridge
import Lax238815Proofs.SpaceBridge.Tests
import Lax238815Proofs.PolyTimeIteration
import Lax238815Proofs.SymbolFilters
import Lax238815Proofs.StepsOnTokens
import Lax238815Proofs.PolyTimeIteration.Loops
import Lax238815Proofs.TokenReading
import Lax238815Proofs.CodeRecogniser
import Lax238815Proofs.FormulaFacts

set_option linter.unusedVariables.analyzeTactics true

/-!
# One linear order and the successor of another

The finite satisfiability problem for `FO²[{⪯₁, S₂}]` is `NExpTime`-complete. Hardness is
inherited from `FO²`. For membership the paper gives a nondeterministic procedure: guess an
output `ψ` of the reduction to Scott normal form, guess a structure of size `2 ^ O(|ψ|)`,
which suffices by the exponential-model property, and check that it is a model of `ψ` by the
three conditions of the preliminaries.
-/

namespace Lax238815Proofs

open Lax434930.PolynomialTime Lax434930.Certificates
open Lax238815.Syntax Lax238815.Semantics Lax238815.OrderedStructures
open Lax238815.ScottNormalForm Lax238815.ThreeConditions Lax238815.FixedWitnesses
open Lax238815.SentenceCodes Lax238815.PolynomialTime Lax238815.DecisionProblems

attribute [local instance] StepsOnTokens.tokFintype

/-! ### The reduction -/

/-- Finite satisfiability of `FO²` reduces in polynomial time to finite satisfiability of
`FO²[{⪯₁, S₂}]`, by the test on the kinds of distinguished symbols with both kinds forbidden:
a word in which no token of a distinguished symbol occurs is kept, and every other word is
sent to the code of `¬⊤`, a no-instance. This is a reduction: the code of a sentence has a
token of a distinguished symbol exactly if the sentence mentions one, so the words sent to `¬⊤`
are no-instances of the first problem (a word that is no code is no instance at all) and a
kept code is the code of a sentence of `FO²[{⪯₁, S₂}]` only if it is the code of a sentence of
`FO²`; such a sentence has a finite model exactly if it has a finite one ordered with respect
to `{⪯₁, S₂}`. -/
theorem OneOrderOneSucc.reduces_two_variable :
    Reduces (finSatProblem ∅) (finSatProblem O) :=
  SymbolFilters.reduces_finSat_of_subset true true (Set.empty_subset _)
    fun o _ => by cases o <;> simp [SymbolFilters.forbidden]

/-- Finite satisfiability of `FO²[{⪯₁, S₂}]` is `NExpTime`-hard, as finite satisfiability of
`FO²` is. The sentence stands after the statement of the theorem, not in its proof. The paper
gives no reduction. The evident argument: a sentence of `FO²` is a sentence of
`FO²[{⪯₁, S₂}]` without distinguished symbols, and it has a finite model if and only if it
has a finite ordered one.
Not in the paper: instances are words, and the two problems are over different sets of codes.
A word that codes a sentence mentioning `⪯₁` or `S₂` is a no-instance of the problem for
`FO²`, though the sentence may have a finite ordered model. So the reduction is not the
identity map: it sends such a word to a fixed no-instance.

Paper: "Hardness comes from~$\FOt$;"
Paper uses: Lax238815.TwoVariableHardness.two_variable_hardness -/
theorem OneOrderOneSucc.step1 : Hard NEXPTIME (finSatProblem O) := by
  exact PolyTimeClosure.Hard.of_reduces
    Lax238815.TwoVariableHardness.two_variable_hardness reduces_two_variable

/-! ### Recognising the codes of the sentences of the fragment -/

section Recogniser

open Lax238815Proofs.CodeFacts Lax238815Proofs.PolyTimeBasics Lax238815Proofs.PolyTimeClosure
open Lax238815Proofs.PolyTimeIteration
open Lax238815Proofs.CodeRecogniser (OrdLetter encOrdState)

/-- The table of the distinguished symbols `⪯₁` and `S₂`, read as by the pass over the
tokens. -/
def OneOrderOneSucc.ordTable (x : Bool × List Bool) : Bool :=
  decide (x = (false, [true]) ∨ x = (true, [true, false]))

/-- The table holds exactly the symbols `⪯₁` and `S₂`. -/
theorem OneOrderOneSucc.ordTable_iff (o : OrdSym) : ordTable (encOrd o) = true ↔ o ∈ O := by
  have h₁ : Nat.bits 1 = [true] := by simp
  have h₂ : Nat.bits 2 = [false, true] := by decide
  have hO : o ∈ O ↔ o = OrdSym.le 1 ∨ o = OrdSym.succ 2 := Iff.rfl
  rw [hO]
  cases o with
  | le i =>
    simp only [ordTable, encOrd, decide_eq_true_eq, Prod.mk.injEq, true_and, false_and,
      Bool.false_eq_true, or_false, OrdSym.le.injEq, reduceCtorEq]
    constructor
    · intro h
      have h' : i.bits = [true] := by simpa using congrArg List.reverse h
      exact nat_bits_injective (h'.trans h₁.symm)
    · rintro rfl
      rw [h₁]
      rfl
  | succ i =>
    simp only [ordTable, encOrd, decide_eq_true_eq, Prod.mk.injEq, true_and, false_and,
      Bool.true_eq_false, false_or, OrdSym.succ.injEq, reduceCtorEq]
    constructor
    · intro h
      have h' : i.bits = [false, true] := by simpa using congrArg List.reverse h
      exact nat_bits_injective (h'.trans h₂.symm)
    · rintro rfl
      rw [h₂]
      rfl

/-- Whether the answer stays positive at a stop token: no symbol is being read, or the
symbol read is `⪯₁` or `S₂`. -/
def OneOrderOneSucc.ordGood (acc : List OrdLetter) : Bool :=
  decide (acc = [Sum.inl (none, true)]) ||
    (decide (acc = [Sum.inl (some false, true), Sum.inr true]) ||
      decide (acc = [Sum.inl (some true, true), Sum.inr true, Sum.inr false]))

/-- At a stop token the answer on words is the answer of the pass. -/
theorem OneOrderOneSucc.ordGood_encOrdState (s : OrdState) :
    ordGood (encOrdState s) = (s.2 && (match s.1 with
      | none => true
      | some x => ordTable x)) := by
  rcases s with ⟨_ | ⟨k, ds⟩, ok⟩
  · cases ok <;> rfl
  · rcases ds with _ | ⟨d₁, _ | ⟨d₂, _ | ⟨d₃, ds⟩⟩⟩
    · cases k <;> cases ok <;> rfl
    · cases k <;> cases ok <;> cases d₁ <;> rfl
    · cases k <;> cases ok <;> cases d₁ <;> cases d₂ <;> rfl
    · cases k <;> cases ok <;> simp [ordGood, encOrdState, ordTable]

/-- The test `ordGood` is computable in polynomial time. -/
theorem OneOrderOneSucc.polyTime_ordGood :
    PolyTime (fun acc : List OrdLetter => [ordGood acc]) :=
  SpaceBridge.polyTime_test_or (polyTime_decide_eq polyTime_id (polyTime_const _))
    (SpaceBridge.polyTime_test_or (polyTime_decide_eq polyTime_id (polyTime_const _))
      (polyTime_decide_eq polyTime_id (polyTime_const _)))

end Recogniser

/-- Not in the paper: the paper's procedure is given a sentence of `FO²[{⪯₁, S₂}]`, whereas a
machine is given a word. The words that are codes of such sentences are recognised in
polynomial time.
Paper uses: none -/
theorem OneOrderOneSucc.fragment_mem_P : problem (FO2 O : Set (Formula ℕ ℕ)) ∈ P := by
  open Lax238815Proofs.CodeFacts Lax238815Proofs.PolyTimeBasics Lax238815Proofs.PolyTimeClosure
    Lax238815Proofs.PolyTimeIteration Lax238815Proofs.CodeRecogniser in
  -- the three tests: the stack machine accepts, the tokens write the word back, and the
  -- distinguished symbols are `⪯₁` and `S₂`
  have h₁ : PolyTime (fun w : Word => [decide ((StepsOnTokens.dec w).foldl
      (fun acc a => stkStep ⟨false, true, true, true⟩ a acc) [some (Obl.form (false, false))]
        = [])]) :=
    polyTime_stk _ _
  have h₂ : PolyTime (fun w : Word => [decide ((StepsOnTokens.dec w).flatMap Token.bits = w)]) :=
    polyTime_decide_eq (polyTime_flatMap_comp StepsOnTokens.pt_dec Token.bits) polyTime_id
  have h₃ : PolyTime (fun w : Word => [ordOk ((StepsOnTokens.dec w).foldl
      (fun acc t => ordStepW ordGood t acc) (encOrdState (none, true))).head?]) :=
    polyTime_comp (polyTime_comp StepsOnTokens.pt_dec (polyTime_ordRunT polyTime_ordGood))
      (polyTime_headTest ordOk)
  refine mem_P_of_polyTime_char
    (SpaceBridge.polyTime_test_and h₁ (SpaceBridge.polyTime_test_and h₂ h₃)) fun w => ?_
  simp only [List.cons.injEq, and_true, Bool.and_eq_true, decide_eq_true_eq]
  have hstack : (StepsOnTokens.dec w).foldl
      (fun acc a => stkStep ⟨false, true, true, true⟩ a acc) [some (Obl.form (false, false))]
        = stkEnc (run ⟨false, true, true, true⟩ (some [Obl.form (false, false)])
          (StepsOnTokens.dec w)) :=
    foldl_stkStep ⟨false, true, true, true⟩ (StepsOnTokens.dec w)
      (some [Obl.form (false, false)])
  rw [hstack, stkEnc_eq_nil, ← and_assoc, ← mem_problem_good_iff_dec]
  constructor
  · rintro ⟨⟨φ, hφ, rfl⟩, hord⟩
    rw [code, StepsOnTokens.dec_bits, ← encOrdState_scan ordGood_encOrdState,
      ordOk_encOrdState, ordScan_tokens_iff ordTable_iff] at hord
    obtain ⟨hsent, hfree⟩ := good_countingFree_iff.mp hφ
    exact ⟨φ, ⟨⟨hsent, hord⟩, hfree⟩, rfl⟩
  · rintro ⟨φ, ⟨⟨hsent, hord⟩, hfree⟩, rfl⟩
    refine ⟨⟨φ, good_countingFree_iff.mpr ⟨hsent, hfree⟩, rfl⟩, ?_⟩
    rw [code, StepsOnTokens.dec_bits, ← encOrdState_scan ordGood_encOrdState,
      ordOk_encOrdState, ordScan_tokens_iff ordTable_iff]
    exact hord

/-- The procedure `T` of the reduction to Scott normal form, for `O = {⪯₁, S₂}`: every run on
a sentence `φ` of `FO²[O]` outputs a sentence `ψ` in Scott normal form of size at most
`c * |φ| ^ d`, and `φ` has a finite ordered model if and only if some run outputs a `ψ` that
does.

Paper: "Given $\varphi \in \FOt[\set{\lesseq_1,\pS_2}]$, we guess an output~$\psi$ of the
procedure from Fact~\ref{fact:scott},"
Paper uses: Lax238815.Scott.scott -/
theorem OneOrderOneSucc.step2 : ∃ (T : Procedure) (c d : ℕ),
    ∀ φ : Formula ℕ ℕ, φ ∈ (FO2 O : Set (Formula ℕ ℕ)) →
      (∀ y, T.IsRun (code φ) y →
        ∃ ψ : Formula ℕ ℕ, T.output (code φ) y = code ψ ∧
          InNormalForm O ψ ∧ ψ.size ≤ c * φ.size ^ d) ∧
      (FinSat O φ ↔
        ∃ (y : Word) (ψ : Formula ℕ ℕ),
          T.IsRun (code φ) y ∧ T.output (code φ) y = code ψ ∧ FinSat O ψ) := by
  exact Lax238815.Scott.scott O (Set.toFinite {OrdSym.le 1, OrdSym.succ 2})

/-- A sentence `ψ` in Scott normal form that has a finite ordered model has one with at most
`2 ^ (e * |ψ|)` elements.

Paper: "then a structure~$\strA$ of size~$2^{O(|\psi|)}$~(Lemma~\ref{lem:exp-model}
for~$\psi$),"
Paper uses: Lax238815.ExpModel.exp_model -/
theorem OneOrderOneSucc.step3 : ∃ e : ℕ, ∀ ψ : Formula ℕ ℕ, InNormalForm O ψ → FinSat O ψ →
    ∃ (A : Type) (_ : Finite A) (_ : Nonempty A) (𝔄 : Struct ℕ ℕ A),
      Ordered O 𝔄 ∧ 𝔄.Models ψ ∧ Nat.card A ≤ 2 ^ (e * ψ.size) := by
  obtain ⟨e, he⟩ := Lax238815.ExpModel.exp_model
  exact ⟨e, fun ψ hnf hsat => he ψ hnf hsat⟩

/-- A structure is an ordered model of the sentence in Scott normal form with conjuncts `χ`
and `χ₁, …, χₘ` if and only if it is ordered, every realised type entails `χ`, and every
element has its `m` witnesses. The sentence cites the preliminaries and no numbered result;
`Paper uses` is a reading: the passage meant is the one on the three conditions.

Paper: "For this we check, as in the preliminaries,"
Paper uses: Lax238815.ThreeConditions.three_conditions -/
theorem OneOrderOneSucc.step4 {A : Type} [Finite A] [Nonempty A] {m : ℕ}
    (χ : Formula ℕ ℕ) (χs : Fin m → Formula ℕ ℕ) (hnf : IsNormalForm O χ χs)
    (𝔄 : Struct ℕ ℕ A) :
    (Ordered O 𝔄 ∧ 𝔄.Models (scott χ χs)) ↔
      Ordered O 𝔄 ∧ TypesEntail 𝔄 χ ∧ ∀ a, ∃ w : Fin m → A, Witnesses 𝔄 χs a w := by
  exact Lax238815.ThreeConditions.three_conditions O χ χs hnf 𝔄

section Verifier

open Lax238815Proofs.PolyTimeBasics Lax238815Proofs.PolyTimeClosure
open Lax238815Proofs.PolyTimeIteration Polynomial
open Lax238815Proofs.TokenReading

/-! ### The description of a structure

The input is a pair of words: the code of the sentence, of length `L`, and a certificate. The
certificate is `N` ones and a zero; then `N` rows of `N` bits, the number of ones in row `i`
being the rank of the element `i` in the second order; then entries, each made of a key of
`2L` bits (the binary digits of the name of a predicate, each after a one, padded with zeros),
`N` bits of the unary relation and `N * N` bits of the binary relation, the pair `(i, j)` at
place `i * N + j`. The elements are the numbers below `N`, and the first order is their order.
-/

/-- The number of elements: the length of the leading block of ones of the second word. -/
def OneOrderOneSucc.nOf (z : Word) : ℕ := ((pairSnd z).takeWhile id).length

/-- The length of the first word; for the code of a sentence, it bounds the number of binary
digits of the names of the predicates of the sentence. -/
def OneOrderOneSucc.lOf (z : Word) : ℕ := (pairFst z).length

/-- The block of the ranks in the second order: `N` rows of `N` bits. -/
def OneOrderOneSucc.piBlock (z : Word) : Word :=
  ((pairSnd z).drop (nOf z + 1)).take (nOf z * nOf z)

/-- The block of the entries of the predicates. -/
def OneOrderOneSucc.entBlock (z : Word) : Word :=
  (pairSnd z).drop (nOf z + 1 + nOf z * nOf z)

/-- The length of an entry: a key of `2L` bits, `N` bits of the unary relation and `N * N`
bits of the binary relation. -/
def OneOrderOneSucc.entSize (z : Word) : ℕ := 2 * lOf z + (nOf z + nOf z * nOf z)

/-- The rank of the element `i` in the second order: the number of ones in its row. -/
def OneOrderOneSucc.rk (z : Word) (i : ℕ) : ℕ :=
  (((piBlock z).drop (i * nOf z)).take (nOf z)).count true

/-- Whether `j` is the successor of `i` in the order of ranks. -/
def OneOrderOneSucc.sBit (z : Word) (i j : ℕ) : Bool :=
  decide (rk z i < rk z j) &&
    (List.range (nOf z)).all (fun c => !(decide (rk z i < rk z c) && decide (rk z c < rk z j)))

/-- The `j`-th entry. -/
def OneOrderOneSucc.entryAt (z : Word) (j : ℕ) : Word :=
  ((entBlock z).drop (j * entSize z)).take (entSize z)

/-- The bits after the key in the entries with key `k`, cut to `N + N * N`: the relations of
the first such entry, if it is complete. -/
def OneOrderOneSucc.lookup (z : Word) (k : Word) : Word :=
  ((List.range (pairSnd z).length).flatMap (fun j =>
    if (entryAt z j).take (2 * lOf z) = k then (entryAt z j).drop (2 * lOf z) else [])).take
      (nOf z + nOf z * nOf z)

/-- The bit `i` of the relations of the first entry with key `k`. -/
def OneOrderOneSucc.relBit (z : Word) (k : Word) (i : ℕ) : Bool := (lookup z k).getD i false

section Context

variable {Γ : Type} [Fintype Γ] {Z : List Γ → Word} (hZ : PolyTime Z)
include hZ

omit [Fintype Γ] in
/-- If `Z` is computable in polynomial time, then the number of elements `nOf (Z w)` is written
in unary in polynomial time. -/
theorem OneOrderOneSucc.polyNat_nOf : PolyNat (fun w => nOf (Z w)) :=
  polyNat_length (polyTime_comp (polyTime_pairSnd_comp hZ) (polyTime_takeWhile id))

omit [Fintype Γ] in
/-- If `Z` is computable in polynomial time, then the length `lOf (Z w)` of the first word is
written in unary in polynomial time. -/
theorem OneOrderOneSucc.polyNat_lOf : PolyNat (fun w => lOf (Z w)) :=
  polyNat_length (polyTime_pairFst_comp hZ)

omit [Fintype Γ] in
/-- If `Z` is computable in polynomial time, then the square of the number of elements of `Z w`
is written in unary in polynomial time. -/
theorem OneOrderOneSucc.polyNat_sq : PolyNat (fun w => nOf (Z w) * nOf (Z w)) :=
  polyNat_mul (polyNat_nOf hZ) (polyNat_nOf hZ)

/-- If `Z` is computable in polynomial time, then so is the block of the ranks of `Z w`. -/
theorem OneOrderOneSucc.polyTime_piBlock : PolyTime (fun w => piBlock (Z w)) :=
  polyTime_takeN (polyTime_dropN (polyTime_pairSnd_comp hZ)
    (polyNat_add (polyNat_nOf hZ) (polyNat_const 1))) (polyNat_sq hZ)

/-- If `Z` is computable in polynomial time, then so is the block of the entries of `Z w`. -/
theorem OneOrderOneSucc.polyTime_entBlock : PolyTime (fun w => entBlock (Z w)) :=
  polyTime_dropN (polyTime_pairSnd_comp hZ)
    (polyNat_add (polyNat_add (polyNat_nOf hZ) (polyNat_const 1)) (polyNat_sq hZ))

/-- If `Z` is computable in polynomial time, then the length of an entry of `Z w` is written in
unary in polynomial time. -/
theorem OneOrderOneSucc.polyNat_entSize : PolyNat (fun w => entSize (Z w)) :=
  polyNat_add (polyNat_mul (polyNat_const 2) (polyNat_lOf hZ))
    (polyNat_add (polyNat_nOf hZ) (polyNat_sq hZ))

/-- If `Z` is computable in polynomial time and the number `I w` is written in unary in
polynomial time, then so is the rank `rk (Z w) (I w)`. -/
theorem OneOrderOneSucc.polyNat_rk {I : List Γ → ℕ} (hI : PolyNat I) :
    PolyNat (fun w => rk (Z w) (I w)) :=
  polyNat_count (polyTime_takeN (polyTime_dropN (polyTime_piBlock hZ)
    (polyNat_mul hI (polyNat_nOf hZ))) (polyNat_nOf hZ))

/-- If `Z` is computable in polynomial time and the numbers `I w` and `J w` are written in unary
in polynomial time, then the test whether `J w` is the successor of `I w` in the order of ranks
of `Z w` is computable in polynomial time. -/
theorem OneOrderOneSucc.polyTime_sBit {I J : List Γ → ℕ} (hI : PolyNat I) (hJ : PolyNat J) :
    PolyTime (fun w => [sBit (Z w) (I w) (J w)]) := by
  have hZ' : PolyTime (fun u : List (Unit ⊕ Γ) => Z (rights u)) :=
    polyTime_comp polyTime_loopInput hZ
  have hI' := polyNat_comp (polyTime_loopInput (Γ := Γ)) hI
  have hJ' := polyNat_comp (polyTime_loopInput (Γ := Γ)) hJ
  have hall := polyTime_allBelow (polyNat_nOf hZ)
    (T := fun c w =>
      !(decide (rk (Z w) (I w) < rk (Z w) c) && decide (rk (Z w) c < rk (Z w) (J w))))
    (G := fun u =>
      !(decide (rk (Z (rights u)) (I (rights u)) < rk (Z (rights u)) (lefts u).length) &&
      decide (rk (Z (rights u)) (lefts u).length < rk (Z (rights u)) (J (rights u)))))
    (SpaceBridge.polyTime_test_not (SpaceBridge.polyTime_test_and
      (polyTime_test_lt (polyNat_rk hZ' hI') (polyNat_rk hZ' polyNat_loopVar))
      (polyTime_test_lt (polyNat_rk hZ' polyNat_loopVar) (polyNat_rk hZ' hJ'))))
    (fun c w => by simp)
  exact SpaceBridge.polyTime_test_and (polyTime_test_lt (polyNat_rk hZ hI) (polyNat_rk hZ hJ)) hall

/-- If `Z` is computable in polynomial time and the number `J w` is written in unary in
polynomial time, then the entry number `J w` of `Z w` is computable in polynomial time. -/
theorem OneOrderOneSucc.polyTime_entryAt {J : List Γ → ℕ} (hJ : PolyNat J) :
    PolyTime (fun w => entryAt (Z w) (J w)) :=
  polyTime_takeN (polyTime_dropN (polyTime_entBlock hZ) (polyNat_mul hJ (polyNat_entSize hZ)))
    (polyNat_entSize hZ)

/-- If `Z` and `K` are computable in polynomial time, then so are the relations of the first
entry with key `K w` in `Z w` (`lookup`). -/
theorem OneOrderOneSucc.polyTime_lookup {K : List Γ → Word} (hK : PolyTime K) :
    PolyTime (fun w => lookup (Z w) (K w)) := by
  have hZ' : PolyTime (fun u : List (Unit ⊕ Γ) => Z (rights u)) :=
    polyTime_comp polyTime_loopInput hZ
  have hK' : PolyTime (fun u : List (Unit ⊕ Γ) => K (rights u)) :=
    polyTime_comp polyTime_loopInput hK
  have he := polyTime_entryAt hZ' polyNat_loopVar
  have hL := polyNat_mul (polyNat_const 2) (polyNat_lOf hZ')
  have hbody := polyTime_cond (polyTime_decide_eq (polyTime_takeN he hL) hK')
    (polyTime_dropN he hL) (polyTime_const (Γ := Unit ⊕ Γ) ([] : Word))
  have hloop := polyTime_rangeFlatMap (polyNat_length (polyTime_pairSnd_comp hZ)) hbody
  refine polyTime_of_eq (polyTime_takeN hloop (polyNat_add (polyNat_nOf hZ) (polyNat_sq hZ)))
    fun w => ?_
  simp only [lookup, lefts_loopEnc, rights_loopEnc, List.length_replicate]
  congr 1
  refine List.flatMap_congr fun j _ => ?_
  by_cases h : (entryAt (Z w) j).take (2 * lOf (Z w)) = K w <;> simp [h]

/-- If `Z` and `K` are computable in polynomial time and the number `I w` is written in unary in
polynomial time, then the bit `I w` of the relations of the first entry with key `K w` in `Z w`
is computable in polynomial time. -/
theorem OneOrderOneSucc.polyTime_relBit {K : List Γ → Word} (hK : PolyTime K) {I : List Γ → ℕ}
    (hI : PolyNat I) : PolyTime (fun w => [relBit (Z w) (K w) (I w)]) :=
  polyTime_getD (polyTime_lookup hZ hK) hI

end Context


/-! ### Evaluating a formula on the described structure, token by token -/

/-- The first variable. -/
def OneOrderOneSucc.var1 (buf : List Token) : Var := (varsOf buf).headD .x

/-- The second variable. -/
def OneOrderOneSucc.var2 (buf : List Token) : Var := (varsOf buf).tail.headD .x

/-- The element assigned to a variable, `x ↦ a` and `y ↦ b`. -/
def OneOrderOneSucc.idxOf (v : Var) (a b : ℕ) : ℕ :=
  match v with
  | .x => a
  | .y => b

/-- The truth of the atom with head token `t` and the tokens `buf` after it, at `a, b`. The
index of `⪯ᵢ` and `Sᵢ` is not read, and neither are constants: only the variables among the
terms are, a missing one being taken as `x`. For an atom whose terms are variables, this is its
truth in the structure described by `z`, and so the intended value for the atoms of
`FO²[{⪯₁, S₂}]` without constants. -/
def OneOrderOneSucc.atomBit (t : Token) (buf : List Token) (z : Word) (a b : ℕ) : Bool :=
  match t with
  | .eq => decide (idxOf (var1 buf) a b = idxOf (var2 buf) a b)
  | .le => decide (idxOf (var1 buf) a b ≤ idxOf (var2 buf) a b)
  | .succ => sBit z (idxOf (var1 buf) a b) (idxOf (var2 buf) a b)
  | .rel =>
    if (varsOf buf).length = 1 then
      relBit z (padKey (lOf z) (digitsOf buf)) (idxOf (var1 buf) a b)
    else if (varsOf buf).length = 2 then
      relBit z (padKey (lOf z) (digitsOf buf))
        (nOf z + (idxOf (var1 buf) a b * nOf z + idxOf (var2 buf) a b))
    else false
  | _ => false

/-- The place in a table of the element `c` assigned to the quantified variable. -/
def OneOrderOneSucc.qIdx (N : ℕ) (v : Var) (a b c : ℕ) : ℕ :=
  match v with
  | .x => c * N + b
  | .y => a * N + c

/-- The stack of tables after a token. -/
def OneOrderOneSucc.stepStack (t : Token) (z : Word) (buf : List Token) (st : List Bool) :
    List Bool :=
  match t with
  | .verum => boolTable (nOf z) (fun _ _ => true) ++ st
  | .neg => (st.take (nOf z * nOf z)).map not ++ st.drop (nOf z * nOf z)
  | .and => List.zipWith (· && ·) (st.take (nOf z * nOf z))
      ((st.drop (nOf z * nOf z)).take (nOf z * nOf z)) ++
        st.drop (nOf z * nOf z + nOf z * nOf z)
  | .or => List.zipWith (· || ·) (st.take (nOf z * nOf z))
      ((st.drop (nOf z * nOf z)).take (nOf z * nOf z)) ++
        st.drop (nOf z * nOf z + nOf z * nOf z)
  | .ex => boolTable (nOf z) (fun a b => (List.range (nOf z)).any fun c =>
      st.getD (qIdx (nOf z) (var1 buf) a b c) false) ++ st.drop (nOf z * nOf z)
  | .all => boolTable (nOf z) (fun a b => (List.range (nOf z)).all fun c =>
      st.getD (qIdx (nOf z) (var1 buf) a b c) false) ++ st.drop (nOf z * nOf z)
  | .eq | .le | .succ | .rel => boolTable (nOf z) (fun a b => atomBit t buf z a b) ++ st
  | _ => st

/-- One step of the evaluation: the tokens read since the last atom as letters of the first
kind, the stack of tables as letters of the second kind. -/
def OneOrderOneSucc.evStep (t : Token) (z : Word) (acc : List (Token ⊕ Bool)) :
    List (Token ⊕ Bool) :=
  (stepBuf t (lefts acc)).map Sum.inl ++ (stepStack t z (lefts acc) (rights acc)).map Sum.inr

section Steps

variable {Γ : Type} [Fintype Γ]

/-- The word inside two nested loop encodings, read back, is computable in polynomial time. -/
theorem OneOrderOneSucc.polyTime_base2 :
    PolyTime (fun u : List (Unit ⊕ (Unit ⊕ Γ)) => rights (rights u)) :=
  polyTime_comp polyTime_loopInput polyTime_loopInput

/-- Under two nested loop encodings, the loop variable of the outer loop, read back in unary, is
computable in polynomial time. -/
theorem OneOrderOneSucc.polyNat_outerVar :
    PolyNat (fun u : List (Unit ⊕ (Unit ⊕ Γ)) => (lefts (rights u)).length) :=
  polyNat_comp polyTime_loopInput polyNat_loopVar

/-- The variable `x`. -/
def OneOrderOneSucc.isX : Var → Bool
  | .x => true
  | .y => false

/-- For a list of variables, `head?` with the default `x` agrees with
`headD` with the default `x`. -/
theorem OneOrderOneSucc.head?_getD_eq_headD (l : List Var) : l.head?.getD .x = l.headD .x := by
  cases l <;> rfl

omit [Fintype Γ] in
/-- If `B` is computable in polynomial time, then so is the test whether the first variable of
`B w` is `x`. -/
theorem OneOrderOneSucc.polyTime_var1_x {B : List Γ → List Token} (hB : PolyTime B) :
    PolyTime (fun w => [isX (var1 (B w))]) := by
  have := varFintype
  refine polyTime_of_eq (polyTime_comp (polyTime_comp hB (polyTime_filterMap tokVar))
    (polyTime_headTest fun o => isX (o.getD .x))) fun w => ?_
  simp only [Function.comp_apply, var1, varsOf, head?_getD_eq_headD]

omit [Fintype Γ] in
/-- If `B` is computable in polynomial time, then so is the test whether the second variable of
`B w` is `x`. -/
theorem OneOrderOneSucc.polyTime_var2_x {B : List Γ → List Token} (hB : PolyTime B) :
    PolyTime (fun w => [isX (var2 (B w))]) := by
  have := varFintype
  refine polyTime_of_eq (polyTime_comp (polyTime_comp (polyTime_comp hB
    (polyTime_filterMap tokVar)) polyTime_tail)
    (polyTime_headTest fun o => isX (o.getD .x))) fun w => ?_
  simp only [Function.comp_apply, var2, varsOf, head?_getD_eq_headD]

/-- The element assigned to `v` is `a` if `v` is `x`, and `b` otherwise. -/
theorem OneOrderOneSucc.idxOf_eq (v : Var) (a b : ℕ) :
    idxOf v a b = if isX v then a else b := by
  cases v <;> rfl

omit [Fintype Γ] in
/-- If `B` is computable in polynomial time and the numbers `A w` and `C w` are written in unary
in polynomial time, then so is the element assigned to the first variable of `B w` under
`x ↦ A w`, `y ↦ C w`. -/
theorem OneOrderOneSucc.polyNat_idx1 {B : List Γ → List Token} (hB : PolyTime B)
    {A C : List Γ → ℕ} (hA : PolyNat A) (hC : PolyNat C) :
    PolyNat (fun w => idxOf (var1 (B w)) (A w) (C w)) :=
  polyTime_of_eq (polyNat_cond (polyTime_var1_x hB) hA hC) fun w => by
    simp only [idxOf_eq]

omit [Fintype Γ] in
/-- If `B` is computable in polynomial time and the numbers `A w` and `C w` are written in unary
in polynomial time, then so is the element assigned to the second variable of `B w` under
`x ↦ A w`, `y ↦ C w`. -/
theorem OneOrderOneSucc.polyNat_idx2 {B : List Γ → List Token} (hB : PolyTime B)
    {A C : List Γ → ℕ} (hA : PolyNat A) (hC : PolyNat C) :
    PolyNat (fun w => idxOf (var2 (B w)) (A w) (C w)) :=
  polyTime_of_eq (polyNat_cond (polyTime_var2_x hB) hA hC) fun w => by
    simp only [idxOf_eq]

/-- If `Z` and `B` are computable in polynomial time, then so is the key
`padKey (lOf (Z w)) (digitsOf (B w))` of the name read in `B w`. -/
theorem OneOrderOneSucc.polyTime_key {Z : List Γ → Word} (hZ : PolyTime Z)
    {B : List Γ → List Token} (hB : PolyTime B) :
    PolyTime (fun w => padKey (lOf (Z w)) (digitsOf (B w))) := by
  have hd : PolyTime (fun w => digitsOf (B w)) :=
    polyTime_comp (polyTime_comp hB (polyTime_takeWhile _)) (polyTime_map isOneTok)
  have hL := polyNat_mul (polyNat_const 2) (polyNat_lOf hZ)
  exact polyTime_of_eq (polyTime_takeN (polyTime_append (polyTime_flatMap_comp hd
    (fun d => [true, d])) (polyTime_comp hL (polyTime_map fun _ => false))) hL) fun w => by
      simp [padKey]


/-- If `Z` and `B` are computable in polynomial time and the numbers `A w` and `C w` are written
in unary in polynomial time, then the truth `atomBit t (B w) (Z w) (A w) (C w)` of the atom with
head token `t` is computable in polynomial time. -/
theorem OneOrderOneSucc.polyTime_atomBit (t : Token) {Z : List Γ → Word} (hZ : PolyTime Z)
    {B : List Γ → List Token} (hB : PolyTime B) {A C : List Γ → ℕ} (hA : PolyNat A)
    (hC : PolyNat C) : PolyTime (fun w => [atomBit t (B w) (Z w) (A w) (C w)]) := by
  have := varFintype
  have h₁ := polyNat_idx1 hB hA hC
  have h₂ := polyNat_idx2 hB hA hC
  have hlen : PolyNat (fun w => (varsOf (B w)).length) :=
    polyNat_length (polyTime_comp hB (polyTime_filterMap tokVar))
  have hk := polyTime_key hZ hB
  cases t
  case eq => exact polyTime_test_eq h₁ h₂
  case le => exact polyTime_test_le h₁ h₂
  case succ => exact polyTime_sBit hZ h₁ h₂
  case rel =>
    refine polyTime_of_eq (polyTime_cond (polyTime_test_eq hlen (polyNat_const 1))
      (polyTime_relBit hZ hk h₁) (polyTime_cond (polyTime_test_eq hlen (polyNat_const 2))
        (polyTime_relBit hZ hk (polyNat_add (polyNat_nOf hZ)
          (polyNat_add (polyNat_mul h₁ (polyNat_nOf hZ)) h₂)))
        (polyTime_const [false]))) fun w => ?_
    by_cases e₁ : (varsOf (B w)).length = 1
    · simp [atomBit, e₁]
    · by_cases e₂ : (varsOf (B w)).length = 2 <;> simp [atomBit, e₁, e₂]
  all_goals exact polyTime_const [false]

/-- The place in a table of the element `c` assigned to the quantified variable `v` is
`c * N + b` if `v` is `x`, and `a * N + c` otherwise. -/
theorem OneOrderOneSucc.qIdx_eq (N : ℕ) (v : Var) (a b c : ℕ) :
    qIdx N v a b c = if isX v then c * N + b else a * N + c := by
  cases v <;> rfl

/-- The letters of a step of the evaluation: the input, the tokens read since the last atom,
and the stack of tables. -/
abbrev OneOrderOneSucc.Ctx : Type := Bool ⊕ (Token ⊕ Bool)

/-- The stack of tables after the token `t` is computable in polynomial time from a word over
`Ctx` that holds the input, the tokens read since the last atom and the stack of tables before. -/
theorem OneOrderOneSucc.polyTime_stepStack (t : Token) :
    PolyTime (fun u : List Ctx =>
      stepStack t (lefts u) (lefts (rights u)) (rights (rights u))) := by
  have := varFintype
  have hZ : PolyTime (fun u : List Ctx => lefts u) := polyTime_filterMap _
  have hR : PolyTime (fun u : List Ctx => rights u) := polyTime_filterMap _
  have hB : PolyTime (fun u : List Ctx => lefts (rights u)) :=
    polyTime_comp hR (polyTime_filterMap _)
  have hS : PolyTime (fun u : List Ctx => rights (rights u)) :=
    polyTime_comp hR (polyTime_filterMap _)
  have hN := polyNat_nOf hZ
  have hQ := polyNat_sq hZ
  -- the projections inside a table
  have hZ₂ : PolyTime (fun u : List (Unit ⊕ (Unit ⊕ Ctx)) => lefts (rights (rights u))) :=
    polyTime_comp polyTime_base2 hZ
  have hB₂ : PolyTime (fun u : List (Unit ⊕ (Unit ⊕ Ctx)) =>
      lefts (rights (rights (rights u)))) := (polyTime_comp polyTime_base2 hB :)
  have hS₂ : PolyTime (fun u : List (Unit ⊕ (Unit ⊕ Ctx)) =>
      rights (rights (rights (rights u)))) := (polyTime_comp polyTime_base2 hS :)
  have hquant : ∀ (any : Bool), PolyTime (fun u : List (Unit ⊕ (Unit ⊕ Ctx)) =>
      [if any then (List.range (nOf (lefts (rights (rights u))))).any (fun c =>
        (rights (rights (rights (rights u)))).getD (qIdx (nOf (lefts (rights (rights u))))
          (var1 (lefts (rights (rights (rights u))))) (lefts (rights u)).length
            (lefts u).length c) false)
      else (List.range (nOf (lefts (rights (rights u))))).all (fun c =>
        (rights (rights (rights (rights u)))).getD (qIdx (nOf (lefts (rights (rights u))))
          (var1 (lefts (rights (rights (rights u))))) (lefts (rights u)).length
            (lefts u).length c) false)]) := by
    have hZ₃ := (polyTime_comp (polyTime_loopInput (Γ := Unit ⊕ (Unit ⊕ Ctx))) hZ₂ :)
    have hB₃ := (polyTime_comp (polyTime_loopInput (Γ := Unit ⊕ (Unit ⊕ Ctx))) hB₂ :)
    have hS₃ := (polyTime_comp (polyTime_loopInput (Γ := Unit ⊕ (Unit ⊕ Ctx))) hS₂ :)
    have ha₃ := polyNat_comp (polyTime_loopInput (Γ := Unit ⊕ (Unit ⊕ Ctx))) polyNat_outerVar
    have hb₃ := polyNat_comp (polyTime_loopInput (Γ := Unit ⊕ (Unit ⊕ Ctx))) polyNat_loopVar
    have hc₃ := polyNat_loopVar (Γ := Unit ⊕ (Unit ⊕ Ctx))
    have hN₃ := polyNat_nOf hZ₃
    have hidx := polyNat_cond (polyTime_var1_x hB₃)
      (polyNat_add (polyNat_mul hc₃ hN₃) hb₃) (polyNat_add (polyNat_mul ha₃ hN₃) hc₃)
    have hbit := polyTime_getD hS₃ hidx
    intro any
    cases any
    · exact polyTime_of_eq (polyTime_allBelow (polyNat_nOf hZ₂) hbit fun c w => rfl)
        fun u => by simp [qIdx_eq]
    · exact polyTime_of_eq (polyTime_anyBelow (polyNat_nOf hZ₂) hbit fun c w => rfl)
        fun u => by simp [qIdx_eq]
  have hatom : ∀ t : Token, PolyTime (fun u : List Ctx =>
      boolTable (nOf (lefts u)) (fun a b => atomBit t (lefts (rights u)) (lefts u) a b) ++
        rights (rights u)) := fun t =>
    polyTime_append (polyTime_boolTable hN (polyTime_atomBit t hZ₂ hB₂ polyNat_outerVar
      polyNat_loopVar) fun a b w => by simp) hS
  cases t
  case eq => exact hatom .eq
  case le => exact hatom .le
  case succ => exact hatom .succ
  case rel => exact hatom .rel
  case verum =>
    exact polyTime_append (polyTime_boolTable hN (G := fun _ => true) (polyTime_const [true])
      fun _ _ _ => rfl) hS
  case neg =>
    exact polyTime_append (polyTime_comp (polyTime_takeN hS hQ) (polyTime_map not))
      (polyTime_dropN hS hQ)
  case and =>
    exact polyTime_append (polyTime_zipWith _ (polyTime_takeN hS hQ)
      (polyTime_takeN (polyTime_dropN hS hQ) hQ)) (polyTime_dropN hS (polyNat_add hQ hQ))
  case or =>
    exact polyTime_append (polyTime_zipWith _ (polyTime_takeN hS hQ)
      (polyTime_takeN (polyTime_dropN hS hQ) hQ)) (polyTime_dropN hS (polyNat_add hQ hQ))
  case ex =>
    exact polyTime_append (polyTime_boolTable hN (hquant true) fun a b w => by simp)
      (polyTime_dropN hS hQ)
  case all =>
    exact polyTime_append (polyTime_boolTable hN (hquant false) fun a b w => by simp)
      (polyTime_dropN hS hQ)
  all_goals exact hS

/-- The tokens kept after the token `t` are computable in polynomial time from a word over `Ctx`
that holds the tokens read since the last atom. -/
theorem OneOrderOneSucc.polyTime_stepBuf (t : Token) :
    PolyTime (fun u : List Ctx => stepBuf t (lefts (rights u))) := by
  have hB : PolyTime (fun u : List Ctx => lefts (rights u)) :=
    polyTime_comp (polyTime_filterMap _) (polyTime_filterMap _)
  cases t
  all_goals first
    | exact polyTime_cons _ hB
    | exact polyTime_const []
    | exact hB

/-- One step of the evaluation at the token `t` is computable in polynomial time from a word
over `Ctx` that holds the input and the state of the evaluation. -/
theorem OneOrderOneSucc.polyTime_evStep (t : Token) :
    PolyTime (fun u : List Ctx => evStep t (lefts u) (rights u)) := by
  exact polyTime_tagged (polyTime_stepBuf t) (polyTime_stepStack t)

end Steps

/-! ### The verifier -/

/-- A step of the evaluation adds at most a table and a letter. -/
theorem OneOrderOneSucc.length_evStep_le (t : Token) (z : Word) (acc : List (Token ⊕ Bool)) :
    (evStep t z acc).length ≤ acc.length + (nOf z * nOf z + 1) := by
  have h := length_lefts_add_rights acc
  simp only [evStep, List.length_append, List.length_map]
  cases t <;> simp only [stepBuf, stepStack, List.length_cons, List.length_nil,
    List.length_append, List.length_map, List.length_take, List.length_drop,
    List.length_zipWith, length_boolTable] <;> omega

/-- The stack of tables after the tokens of the first word, read from right to left. -/
def OneOrderOneSucc.evalAll (z : Word) : List (Token ⊕ Bool) :=
  ((StepsOnTokens.dec (pairFst z)).reverse).foldl (fun acc t => evStep t z acc) []

/-- The stack of tables after the tokens of the first word is computable in polynomial time. -/
theorem OneOrderOneSucc.polyTime_evalAll : PolyTime evalAll := by
  have hctr : PolyTime (fun z : Word => (StepsOnTokens.dec (pairFst z)).reverse) :=
    polyTime_comp (polyTime_comp polyTime_pairFst StepsOnTokens.pt_dec) polyTime_reverse
  obtain ⟨pc, hpc⟩ := polyTime_length_le hctr
  obtain ⟨pn, hpn⟩ := polyTime_length_le (polyNat_nOf (Γ := Bool) polyTime_id)
  refine polyTime_foldl_param (step := evStep) polyTime_evStep hctr (param := id) polyTime_id
    (init := fun _ => []) (polyTime_const []) (q := pc * (pn * pn + 1)) fun z k _ => ?_
  have h₁ := length_foldl_le_add_mul (step := fun t acc => evStep t (id z) acc)
    (c := nOf z * nOf z + 1) (fun t acc => length_evStep_le t z acc)
    ((((StepsOnTokens.dec (pairFst z)).reverse)).take k) []
  have h₂ : (((StepsOnTokens.dec (pairFst z)).reverse).take k).length ≤ pc.eval z.length :=
    (List.length_take_le' _ _).trans (hpc z)
  have h₃ : nOf z ≤ pn.eval z.length := by simpa using hpn z
  have h₄ : nOf z * nOf z + 1 ≤ pn.eval z.length * pn.eval z.length + 1 :=
    Nat.add_le_add_right (Nat.mul_le_mul h₃ h₃) 1
  simp only [List.length_nil, Nat.zero_add] at h₁
  simp only [eval_mul, eval_add, eval_one]
  exact h₁.trans (Nat.mul_le_mul h₂ h₄)

/-- The ranks of distinct elements differ. -/
def OneOrderOneSucc.injCheck (z : Word) : Bool :=
  (List.range (nOf z)).all fun c => (List.range (nOf z)).all fun d =>
    decide (c = d) || !decide (rk z c = rk z d)

/-- The test whether distinct elements have distinct ranks is computable in polynomial time. -/
theorem OneOrderOneSucc.polyTime_injCheck : PolyTime (fun z => [injCheck z]) := by
  have hZ₂ : PolyTime (fun u : List (Unit ⊕ (Unit ⊕ Bool)) => rights (rights u)) :=
    polyTime_base2
  have hin := polyTime_allBelow (polyNat_nOf (polyTime_loopInput (Γ := Bool)))
    (SpaceBridge.polyTime_test_or (polyTime_test_eq polyNat_outerVar polyNat_loopVar)
      (SpaceBridge.polyTime_test_not (polyTime_test_eq (polyNat_rk hZ₂ polyNat_outerVar)
        (polyNat_rk hZ₂ polyNat_loopVar)))) fun c w => rfl
  refine polyTime_of_eq (polyTime_allBelow (polyNat_nOf polyTime_id) hin fun c w => rfl)
    fun z => ?_
  simp [injCheck]

/-- The verifier: the structure is not empty, the ranks in the second order are distinct, and
the table of the sentence holds everywhere. -/
def OneOrderOneSucc.verifier (z : Word) : Bool :=
  decide (0 < nOf z) && (injCheck z && (rights (evalAll z)).all id)

/-- The verifier is computable in polynomial time. -/
theorem OneOrderOneSucc.polyTime_verifier : PolyTime (fun z => [verifier z]) := by
  exact SpaceBridge.polyTime_test_and (polyTime_test_lt (polyNat_const 0)
    (polyNat_nOf polyTime_id)) (SpaceBridge.polyTime_test_and polyTime_injCheck
      (polyTime_comp (polyTime_comp polyTime_evalAll (polyTime_filterMap _)) (polyTime_all id)))

/-! ### The evaluation is correct -/

/-- A formula is simple: no counting quantifiers, and only variables as terms. -/
def OneOrderOneSucc.Simple (φ : Formula ℕ ℕ) : Prop :=
  φ.CountingFree ∧ ∀ α ∈ φ.atoms, ∀ t ∈ α.terms, ∃ v, t = Term.var v

/-- Reading from right to left tokens that are all kept (`isBufTok`) puts them in front of the
tokens read since the last atom and leaves the stack of tables unchanged. -/
theorem OneOrderOneSucc.foldl_push (z : Word) (l buf : List Token) (st : List Bool)
    (hl : ∀ t ∈ l, isBufTok t = true) :
    l.reverse.foldl (fun acc t => evStep t z acc) (buf.map Sum.inl ++ st.map Sum.inr) =
      (l ++ buf).map Sum.inl ++ st.map Sum.inr := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    rw [List.reverse_cons, List.foldl_append, ih fun u hu => hl u (List.mem_cons_of_mem _ hu)]
    have ht := hl t List.mem_cons_self
    simp only [List.foldl_cons, List.foldl_nil, evStep, lefts_append, lefts_map_inl,
      lefts_map_inr, List.append_nil, rights_append, rights_map_inl, rights_map_inr,
      List.nil_append]
    cases t <;> simp_all [isBufTok, stepBuf, stepStack]

/-- The first variable of the single token `x` is `x`. -/
theorem OneOrderOneSucc.var1_x : var1 [Token.x] = Var.x := rfl

/-- The first variable of the single token `y` is `y`. -/
theorem OneOrderOneSucc.var1_y : var1 [Token.y] = Var.y := rfl

/-- Some number below `N` satisfies `f` exactly if `(List.range N).any f` holds. -/
theorem OneOrderOneSucc.any_range_eq {N : ℕ} (f : ℕ → Bool) :
    (List.range N).any f = true ↔ ∃ c < N, f c = true := by
  simp

/-- Every number below `N` satisfies `f` exactly if `(List.range N).all f` holds. -/
theorem OneOrderOneSucc.all_range_eq {N : ℕ} (f : ℕ → Bool) :
    (List.range N).all f = true ↔ ∀ c < N, f c = true := by
  simp

open Classical in
/-- Reading the tokens of a simple formula from right to left pushes its table, provided that
the table of every atom is right. -/
theorem OneOrderOneSucc.fold_tokens {B : Type} (𝔅 : Struct ℕ ℕ B) (z : Word) (σ : ℕ → B)
    (hsurj : ∀ c, ∃ i < nOf z, σ i = c) (φ : Formula ℕ ℕ) (hφ : Simple φ)
    (hat : ∀ α ∈ φ.atoms, ∀ a < nOf z, ∀ b < nOf z,
      atomBit (atomHead α) (atomTail α) z a b = decide (𝔅.HoldsAtom (asg (σ a) (σ b)) α))
    (st : List Bool) :
    (tokens φ).reverse.foldl (fun acc t => evStep t z acc) (st.map Sum.inr) =
      (boolTable (nOf z) (fun a b => decide (𝔅.Sat (asg (σ a) (σ b)) φ)) ++ st).map Sum.inr := by
  have hst : ∀ l : List Bool, l.map (Sum.inr : Bool → Token ⊕ Bool) =
      ([] : List Token).map Sum.inl ++ l.map Sum.inr := fun l => rfl
  induction φ generalizing st with
  | verum =>
    simp only [tokens, List.reverse_singleton, List.foldl_cons, List.foldl_nil, evStep,
      lefts_map_inr, rights_map_inr, stepBuf, stepStack, List.map_nil, List.nil_append]
    congr 2
    apply boolTable_congr
    intro a _ b _
    exact (decide_eq_true (p := 𝔅.Sat (asg (σ a) (σ b)) Formula.verum) trivial).symm
  | atom α =>
    rw [tokens, atomTokens_eq, List.reverse_cons, List.foldl_append, hst,
      foldl_push z _ [] st (isBufTok_atomTail α (hφ.2 α (by simp [Formula.atoms])))]
    have hS : stepStack (atomHead α) z (atomTail α) st =
        boolTable (nOf z) (fun a b => atomBit (atomHead α) (atomTail α) z a b) ++ st := by
      rcases α with _ | ⟨_ | _, _, _⟩ | _ <;> rfl
    have hB : stepBuf (atomHead α) (atomTail α ++ []) = [] := by
      rcases α with _ | ⟨_ | _, _, _⟩ | _ <;> rfl
    rw [List.append_nil] at hB
    simp only [List.foldl_cons, List.foldl_nil, evStep, lefts_append, lefts_map_inl,
      lefts_map_inr, rights_append, rights_map_inl, rights_map_inr, List.nil_append,
      List.append_nil]
    rw [hB, hS, List.map_nil, List.nil_append]
    congr 2
    apply boolTable_congr
    intro a ha b hb
    rw [hat α (by simp [Formula.atoms]) a ha b hb]
    rfl
  | neg φ ih =>
    rw [tokens, List.reverse_cons, List.foldl_append, ih ⟨hφ.1, hφ.2⟩ hat st]
    simp only [List.foldl_cons, List.foldl_nil, evStep, lefts_map_inr, rights_map_inr,
      stepBuf, stepStack, List.map_nil, List.nil_append]
    rw [List.take_left' (length_boolTable _ _), List.drop_left' (length_boolTable _ _),
      map_not_boolTable]
    congr 2
    apply boolTable_congr
    intro a _ b _
    refine Bool.eq_iff_iff.mpr ?_
    simp only [decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
    exact Iff.rfl
  | and φ ψ ih₁ ih₂ =>
    have h₁ : Simple φ := ⟨hφ.1.1, fun α hα => hφ.2 α (Or.inl hα)⟩
    have h₂ : Simple ψ := ⟨hφ.1.2, fun α hα => hφ.2 α (Or.inr hα)⟩
    rw [tokens, List.reverse_cons, List.reverse_append, List.foldl_append, List.foldl_append,
      ih₂ h₂ (fun α hα => hat α (Or.inr hα)) st, ih₁ h₁ (fun α hα => hat α (Or.inl hα))]
    simp only [List.foldl_cons, List.foldl_nil, evStep, lefts_map_inr, rights_map_inr,
      stepBuf, stepStack, List.map_nil, List.nil_append]
    rw [List.take_left' (length_boolTable _ _), List.drop_left' (length_boolTable _ _),
      List.take_left' (length_boolTable _ _), ← List.drop_drop,
      List.drop_left' (length_boolTable _ _), List.drop_left' (length_boolTable _ _),
      zipWith_boolTable]
    congr 2
    apply boolTable_congr
    intro a _ b _
    refine Bool.eq_iff_iff.mpr ?_
    simp only [decide_eq_true_eq, Bool.and_eq_true]
    exact Iff.rfl
  | or φ ψ ih₁ ih₂ =>
    have h₁ : Simple φ := ⟨hφ.1.1, fun α hα => hφ.2 α (Or.inl hα)⟩
    have h₂ : Simple ψ := ⟨hφ.1.2, fun α hα => hφ.2 α (Or.inr hα)⟩
    rw [tokens, List.reverse_cons, List.reverse_append, List.foldl_append, List.foldl_append,
      ih₂ h₂ (fun α hα => hat α (Or.inr hα)) st, ih₁ h₁ (fun α hα => hat α (Or.inl hα))]
    simp only [List.foldl_cons, List.foldl_nil, evStep, lefts_map_inr, rights_map_inr,
      stepBuf, stepStack, List.map_nil, List.nil_append]
    rw [List.take_left' (length_boolTable _ _), List.drop_left' (length_boolTable _ _),
      List.take_left' (length_boolTable _ _), ← List.drop_drop,
      List.drop_left' (length_boolTable _ _), List.drop_left' (length_boolTable _ _),
      zipWith_boolTable]
    congr 2
    apply boolTable_congr
    intro a _ b _
    refine Bool.eq_iff_iff.mpr ?_
    simp only [decide_eq_true_eq, Bool.or_eq_true]
    exact Iff.rfl
  | ex v φ ih =>
    rw [tokens, List.reverse_cons, List.reverse_cons, List.foldl_append, List.foldl_append,
      ih ⟨hφ.1, hφ.2⟩ hat st]
    have hq : ∀ c < nOf z, ∀ a < nOf z, ∀ b < nOf z,
        (boolTable (nOf z) (fun a b => decide (𝔅.Sat (asg (σ a) (σ b)) φ)) ++ st).getD
          (qIdx (nOf z) v a b c) false =
        decide (𝔅.Sat (Function.update (asg (σ a) (σ b)) v (σ c)) φ) := by
      intro c hc a ha b hb
      rw [List.getD_append _ _ _ _ (by
        rw [length_boolTable]
        cases v
        · simp only [qIdx]; nlinarith
        · simp only [qIdx]; nlinarith)]
      cases v
      · rw [qIdx, getD_boolTable _ _ hc hb, FormulaFacts.update_asg_x]
      · rw [qIdx, getD_boolTable _ _ ha hc, FormulaFacts.update_asg_y]
    cases v <;>
    · simp only [List.foldl_cons, List.foldl_nil, evStep, lefts_map_inr, rights_map_inr,
        stepBuf, stepStack, List.map_nil, List.nil_append, varToken, lefts_cons_inl,
        rights_cons_inl, List.map_cons, List.singleton_append]
      rw [List.drop_left' (length_boolTable _ _)]
      congr 2
      apply boolTable_congr
      intro a ha b hb
      refine Bool.eq_iff_iff.mpr ?_
      rw [any_range_eq, decide_eq_true_eq, Struct.Sat]
      constructor
      · rintro ⟨c, hc, h⟩
        simp only [var1_x, var1_y] at h
        rw [hq c hc a ha b hb, decide_eq_true_eq] at h
        exact ⟨σ c, h⟩
      · rintro ⟨d, h⟩
        obtain ⟨c, hc, rfl⟩ := hsurj d
        refine ⟨c, hc, ?_⟩
        simp only [var1_x, var1_y]
        rw [hq c hc a ha b hb, decide_eq_true_eq]
        exact h
  | all v φ ih =>
    rw [tokens, List.reverse_cons, List.reverse_cons, List.foldl_append, List.foldl_append,
      ih ⟨hφ.1, hφ.2⟩ hat st]
    have hq : ∀ c < nOf z, ∀ a < nOf z, ∀ b < nOf z,
        (boolTable (nOf z) (fun a b => decide (𝔅.Sat (asg (σ a) (σ b)) φ)) ++ st).getD
          (qIdx (nOf z) v a b c) false =
        decide (𝔅.Sat (Function.update (asg (σ a) (σ b)) v (σ c)) φ) := by
      intro c hc a ha b hb
      rw [List.getD_append _ _ _ _ (by
        rw [length_boolTable]
        cases v
        · simp only [qIdx]; nlinarith
        · simp only [qIdx]; nlinarith)]
      cases v
      · rw [qIdx, getD_boolTable _ _ hc hb, FormulaFacts.update_asg_x]
      · rw [qIdx, getD_boolTable _ _ ha hc, FormulaFacts.update_asg_y]
    cases v <;>
    · simp only [List.foldl_cons, List.foldl_nil, evStep, lefts_map_inr, rights_map_inr,
        stepBuf, stepStack, List.map_nil, List.nil_append, varToken, lefts_cons_inl,
        rights_cons_inl, List.map_cons, List.singleton_append]
      rw [List.drop_left' (length_boolTable _ _)]
      congr 2
      apply boolTable_congr
      intro a ha b hb
      refine Bool.eq_iff_iff.mpr ?_
      rw [all_range_eq, decide_eq_true_eq, Struct.Sat]
      constructor
      · intro h d
        obtain ⟨c, hc, rfl⟩ := hsurj d
        have := h c hc
        simp only [var1_x, var1_y] at this
        rw [hq c hc a ha b hb, decide_eq_true_eq] at this
        exact this
      · intro h c hc
        simp only [var1_x, var1_y]
        rw [hq c hc a ha b hb, decide_eq_true_eq]
        exact h (σ c)
  | exGe _ _ _ _ => exact absurd hφ.1 id

/-! ### Soundness: an accepted description gives a structure -/

/-- The assignment `x ↦ σ a`, `y ↦ σ b` sends a variable `v` to the image under `σ` of the
element assigned to `v` by `x ↦ a`, `y ↦ b`. -/
theorem OneOrderOneSucc.asg_idx {B : Type} (σ : ℕ → B) (a b : ℕ) (v : Var) :
    asg (σ a) (σ b) v = σ (idxOf v a b) := by
  cases v <;> rfl

/-- If `a` and `b` are below `N`, then so is the element assigned to any variable. -/
theorem OneOrderOneSucc.idxOf_lt {N a b : ℕ} (v : Var) (ha : a < N) (hb : b < N) :
    idxOf v a b < N := by
  cases v
  · exact ha
  · exact hb

/-- The structure described by an input with at least one element, on the numbers below `N`:
every `⪯ᵢ` is the order of the numbers and every `Sᵢ` the successor in the order of ranks, so
`⪯₂` is not the order that induces `S₂`; only `⪯₁` and `S₂` are constrained by `Ordered O`, and
the sentences of `FO²[{⪯₁, S₂}]` mention no other order symbol. A predicate of arity `1` or `2`
is read from its entry, one of another arity is empty, and every constant denotes the element
`0`; sentences in Scott normal form have no constants. -/
def OneOrderOneSucc.decStruct (z : Word) (h : 0 < nOf z) : Struct ℕ ℕ (Fin (nOf z)) where
  rel P l := match l with
    | [c] => relBit z (padKey (lOf z) (Nat.bits P)) c.val = true
    | [c, d] => relBit z (padKey (lOf z) (Nat.bits P)) (nOf z + (c.val * nOf z + d.val)) = true
    | _ => False
  const _ := ⟨0, h⟩
  ord o c d := match o with
    | .le _ => c.val ≤ d.val
    | .succ _ => sBit z c.val d.val = true

/-- The element with a given number. -/
def OneOrderOneSucc.decElem (z : Word) (h : 0 < nOf z) (i : ℕ) : Fin (nOf z) :=
  if hi : i < nOf z then ⟨i, hi⟩ else ⟨0, h⟩

/-- For `i` below the number of elements, the element with the number `i` is `i`. -/
theorem OneOrderOneSucc.decElem_val {z : Word} (h : 0 < nOf z) {i : ℕ} (hi : i < nOf z) :
    (decElem z h i).val = i := by
  simp [decElem, hi]

open Classical in
/-- For an atom whose terms are variables, and for `a` and `b` below the number of elements,
`atomBit` gives the truth of the atom in the described structure under the assignment `x ↦ a`,
`y ↦ b`. -/
theorem OneOrderOneSucc.decStruct_atoms (z : Word) (h : 0 < nOf z) (α : Atom ℕ ℕ)
    (hα : ∀ t ∈ α.terms, ∃ v, t = Term.var v) (a : ℕ) (ha : a < nOf z) (b : ℕ)
    (hb : b < nOf z) :
    atomBit (atomHead α) (atomTail α) z a b =
      decide ((decStruct z h).HoldsAtom (asg (decElem z h a) (decElem z h b)) α) := by
  have hval : ∀ v, (decElem z h (idxOf v a b)).val = idxOf v a b :=
    fun v => decElem_val h (idxOf_lt v ha hb)
  refine Bool.eq_iff_iff.mpr ?_
  rw [decide_eq_true_eq]
  rcases α with ⟨s, t⟩ | ⟨o, s, t⟩ | ⟨P, ts⟩
  · obtain ⟨v₁, rfl⟩ := hα s (by simp [Atom.terms])
    obtain ⟨v₂, rfl⟩ := hα t (by simp [Atom.terms])
    have h₁ : var1 (atomTail (.eq (Term.var v₁) (Term.var v₂))) = v₁ := by
      cases v₁ <;> cases v₂ <;> rfl
    have h₂ : var2 (atomTail (.eq (Term.var v₁) (Term.var v₂))) = v₂ := by
      cases v₁ <;> cases v₂ <;> rfl
    simp only [atomHead, atomBit, h₁, h₂, decide_eq_true_eq, Struct.HoldsAtom, Struct.val,
      asg_idx (decElem z h)]
    rw [Fin.ext_iff, hval, hval]
  · obtain ⟨v₁, rfl⟩ := hα s (by simp [Atom.terms])
    obtain ⟨v₂, rfl⟩ := hα t (by simp [Atom.terms])
    have hv : ∀ n, varsOf (numTokens n ++ (termTokens (Term.var v₁ : Term ℕ) ++
        termTokens (Term.var v₂))) = [v₁, v₂] := by
      intro n
      rw [varsOf_numTokens]
      cases v₁ <;> cases v₂ <;> rfl
    cases o with
    | le i =>
      simp only [atomHead, atomBit, var1, var2, atomTail, hv, List.headD, List.tail,
        decide_eq_true_eq, Struct.HoldsAtom, decStruct, Struct.val, asg_idx (decElem z h),
        hval]
    | succ i =>
      simp only [atomHead, atomBit, var1, var2, atomTail, hv, List.headD, List.tail,
        Struct.HoldsAtom, decStruct, Struct.val, asg_idx (decElem z h), hval]
  · obtain ⟨vs, rfl⟩ := terms_vars ts hα
    have hv : varsOf (atomTail (.rel P (vs.map Term.var))) = vs := by
      rw [atomTail, varsOf_numTokens, varsOf, List.filterMap_append]
      have h₀ : List.filterMap tokVar [Token.stop] = [] := rfl
      rw [h₀, List.append_nil]
      exact varsOf_vars vs
    have hd : digitsOf (atomTail (.rel P (vs.map Term.var))) = Nat.bits P := by
      rw [atomTail, digitsOf_numTokens]
    simp only [atomHead, atomBit, var1, var2, hv, hd, Struct.HoldsAtom, decStruct]
    rcases vs with _ | ⟨v₁, _ | ⟨v₂, _ | ⟨v₃, vs⟩⟩⟩
    · simp
    · simp [Struct.val, asg_idx (decElem z h), hval]
    · simp [Struct.val, asg_idx (decElem z h), hval]
    · simp

/-- The test `injCheck` holds exactly if any two elements with the same rank are equal. -/
theorem OneOrderOneSucc.injCheck_iff (z : Word) :
    injCheck z = true ↔ ∀ c < nOf z, ∀ d < nOf z, rk z c = rk z d → c = d := by
  simp only [injCheck, all_range_eq, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not]
  constructor
  · intro h c hc d hd hcd
    rcases h c hc d hd with h' | h'
    · exact h'
    · exact absurd hcd h'
  · intro h c hc d hd
    by_cases hcd : rk z c = rk z d
    · exact Or.inl (h c hc d hd hcd)
    · exact Or.inr hcd

/-- If distinct elements have distinct ranks, then the described structure is ordered with
respect to `{⪯₁, S₂}`. -/
theorem OneOrderOneSucc.decStruct_ordered (z : Word) (h : 0 < nOf z)
    (hinj : injCheck z = true) : Ordered O (decStruct z h) := by
  rw [injCheck_iff] at hinj
  refine ⟨fun i _ => ⟨fun a => le_refl a.val, fun a b h₁ h₂ => Fin.ext (le_antisymm h₁ h₂),
    fun a b c h₁ h₂ => le_trans h₁ h₂, fun a b => le_total a.val b.val⟩, fun i hi => ?_⟩
  have hi2 : i = 2 := by simpa [O] using hi
  subst hi2
  refine ⟨fun c d => rk z c.val ≤ rk z d.val, ⟨fun a => le_refl _,
    fun a b h₁ h₂ => Fin.ext (hinj _ a.isLt _ b.isLt (le_antisymm h₁ h₂)),
    fun a b c h₁ h₂ => le_trans h₁ h₂, fun a b => le_total _ _⟩, ?_,
    fun h' => absurd h' (by simp [O])⟩
  funext c d
  apply propext
  show sBit z c.val d.val = true ↔ _
  simp only [sBit, Bool.and_eq_true, decide_eq_true_eq, all_range_eq, Bool.not_eq_true',
    Bool.and_eq_false_iff, decide_eq_false_iff_not, succOf, strict, not_le, not_exists,
    not_and]
  constructor
  · rintro ⟨h₁, h₂⟩
    refine ⟨⟨h₁.le, h₁⟩, fun e he₁ _ he₂ => ?_⟩
    rcases h₂ e.val e.isLt with h₃ | h₃
    · exact h₃ he₁.2
    · exact h₃ he₂
  · rintro ⟨⟨_, h₁⟩, h₂⟩
    refine ⟨h₁, fun e he => ?_⟩
    by_cases h₃ : rk z c.val < rk z e
    · exact Or.inr fun h₄ => h₂ ⟨e, he⟩ ⟨h₃.le, h₃⟩ h₄.le h₄
    · exact Or.inl h₃

/-- The sentence in Scott normal form is simple. -/
theorem OneOrderOneSucc.simple_scott {m : ℕ} {χ : Formula ℕ ℕ} {χs : Fin m → Formula ℕ ℕ}
    (hnf : IsNormalForm O χ χs) : Simple (scott χ χs) := by
  refine ⟨hnf.2.2.1.2, fun α hα t ht => ?_⟩
  cases t with
  | var v => exact ⟨v, rfl⟩
  | const c =>
    have hc : c ∈ (scott χ χs).consts := ⟨α, hα, Term.const c, ht, rfl⟩
    rw [hnf.2.2.2.1] at hc
    exact absurd hc (Set.notMem_empty c)

open Classical in
/-- The stack of tables after the code of a simple sentence is its table. -/
theorem OneOrderOneSucc.evalAll_code {B : Type} (𝔅 : Struct ℕ ℕ B) (φ : Formula ℕ ℕ) (s : Word)
    (σ : ℕ → B) (hsurj : ∀ c, ∃ i < nOf (pair (code φ) s), σ i = c) (hφ : Simple φ)
    (hat : ∀ α ∈ φ.atoms, ∀ a < nOf (pair (code φ) s), ∀ b < nOf (pair (code φ) s),
      atomBit (atomHead α) (atomTail α) (pair (code φ) s) a b =
        decide (𝔅.HoldsAtom (asg (σ a) (σ b)) α)) :
    rights (evalAll (pair (code φ) s)) =
      boolTable (nOf (pair (code φ) s)) (fun a b => decide (𝔅.Sat (asg (σ a) (σ b)) φ)) := by
  have h := fold_tokens 𝔅 (pair (code φ) s) σ hsurj φ hφ hat []
  rw [evalAll, pairFst_pair, StepsOnTokens.dec_code]
  simp only [List.map_nil, List.append_nil] at h
  rw [h, rights_map_inr]

/-- If the verifier accepts the code of a sentence in Scott normal form paired with a word,
then some finite non-empty structure, the one described by the word, meets the three
conditions. -/
theorem OneOrderOneSucc.verifier_sound {m : ℕ} (χ : Formula ℕ ℕ) (χs : Fin m → Formula ℕ ℕ)
    (hnf : IsNormalForm O χ χs) (s : Word)
    (hV : verifier (pair (code (scott χ χs)) s) = true) :
    ∃ (A : Type) (_ : Finite A) (_ : Nonempty A) (𝔄 : Struct ℕ ℕ A),
      Ordered O 𝔄 ∧ TypesEntail 𝔄 χ ∧ ∀ a, ∃ w : Fin m → A, Witnesses 𝔄 χs a w := by
  classical
  simp only [verifier, Bool.and_eq_true, decide_eq_true_eq] at hV
  obtain ⟨hN, hinj, hall⟩ := hV
  set z := pair (code (scott χ χs)) s
  have hev := evalAll_code (decStruct z hN) (scott χ χs) s (decElem z hN)
    (fun c => ⟨c.val, c.isLt, Fin.ext (decElem_val hN c.isLt)⟩) (simple_scott hnf)
    (fun α hα a ha b hb => decStruct_atoms z hN α ((simple_scott hnf).2 α hα) a ha b hb)
  rw [hev, all_boolTable] at hall
  have hsat := hall 0 hN 0 hN
  rw [decide_eq_true_eq] at hsat
  exact ⟨Fin (nOf z), inferInstance, ⟨⟨0, hN⟩⟩, decStruct z hN, decStruct_ordered z hN hinj,
    (FormulaFacts.sat_scott_iff _ χ χs _).mp hsat⟩

/-! ### Completeness: ranks in linear orders -/

section Ranks

variable {A : Type} [Fintype A] {le : A → A → Prop} (hle : IsLinOrd le)
include hle

open Classical in
/-- The rank of an element in a linear order: the number of elements strictly below it. -/
noncomputable def OneOrderOneSucc.rank (le : A → A → Prop) (a : A) : ℕ :=
  (Finset.univ.filter fun c => strict le c a).card

/-- In a linear order, an element strictly below another has a smaller rank. -/
theorem OneOrderOneSucc.rank_lt_rank {a b : A} (h : strict le a b) : rank le a < rank le b := by
  classical
  refine Finset.card_lt_card ⟨fun c hc => ?_, fun hsub => ?_⟩
  · have hc' := (Finset.mem_filter.mp hc).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle.trans _ _ _ hc'.1 h.1,
      fun h' => hc'.2 (hle.trans _ _ _ h.1 h')⟩
  · have := (Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))).2
    exact this.2 this.1

/-- In a linear order `le`, `le a b` holds exactly if the rank of `a` is at most the rank of
`b`. -/
theorem OneOrderOneSucc.le_iff_rank {a b : A} : le a b ↔ rank le a ≤ rank le b := by
  constructor
  · intro h
    by_cases h' : le b a
    · rw [hle.antisymm a b h h']
    · exact (rank_lt_rank hle ⟨h, h'⟩).le
  · intro h
    by_contra h'
    have hba : le b a := (hle.total a b).resolve_left h'
    exact absurd h (not_le.mpr (rank_lt_rank hle ⟨hba, h'⟩))

/-- In a linear order `le`, `strict le a b` holds exactly if the rank of `a` is smaller than the
rank of `b`. -/
theorem OneOrderOneSucc.strict_iff_rank {a b : A} :
    strict le a b ↔ rank le a < rank le b := by
  rw [strict, le_iff_rank hle, le_iff_rank hle, not_le]
  exact ⟨fun h => h.2, fun h => ⟨h.le, h⟩⟩

/-- In a linear order, distinct elements have distinct ranks. -/
theorem OneOrderOneSucc.rank_injective : Function.Injective (rank le) := by
  intro a b h
  exact hle.antisymm a b ((le_iff_rank hle).mpr h.le) ((le_iff_rank hle).mpr h.ge)

omit hle in
/-- The rank of an element is below the number of elements. -/
theorem OneOrderOneSucc.rank_lt_card (a : A) : rank le a < Fintype.card A := by
  classical
  refine Finset.card_lt_card ⟨Finset.subset_univ _, fun hsub => ?_⟩
  have := (Finset.mem_filter.mp (hsub (Finset.mem_univ a))).2
  exact this.2 this.1

/-- The elements numbered by their ranks. -/
noncomputable def OneOrderOneSucc.rankEquiv : A ≃ Fin (Fintype.card A) :=
  Equiv.ofBijective (fun a => ⟨rank le a, rank_lt_card (le := le) a⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun a b h => rank_injective hle (Fin.mk.inj_iff.mp h), by simp⟩)

/-- The element with a given rank. -/
noncomputable def OneOrderOneSucc.byRank [Nonempty A] (i : ℕ) : A :=
  if h : i < Fintype.card A then (rankEquiv hle).symm ⟨i, h⟩
  else (rankEquiv hle).symm ⟨0, Fintype.card_pos⟩

/-- In a linear order, the element with the rank `i`, for `i` below the number of elements, has
the rank `i`. -/
theorem OneOrderOneSucc.rank_byRank [Nonempty A] {i : ℕ} (hi : i < Fintype.card A) :
    rank le (byRank hle i) = i := by
  have := congrArg Fin.val ((rankEquiv hle).apply_symm_apply ⟨i, hi⟩)
  rw [byRank, dif_pos hi]
  exact this

/-- In a linear order, the element with the rank of `a` is `a`. -/
theorem OneOrderOneSucc.byRank_rank [Nonempty A] (a : A) : byRank hle (rank le a) = a := by
  rw [byRank, dif_pos (rank_lt_card (le := le) a)]
  exact (rankEquiv hle).symm_apply_apply a

end Ranks

/-! ### Completeness: lists of blocks, keys and entries -/

/-- If `f d = []` and `l` has at most `n` entries, then joining the images under `f` of the
entries of `l` at the places below `n`, with the default `d`, gives `l.flatMap f`. -/
theorem OneOrderOneSucc.flatMap_range_getD {α β : Type} (l : List α) (d : α) (f : α → List β)
    (hd : f d = []) (n : ℕ) (hn : l.length ≤ n) :
    (List.range n).flatMap (fun j => f (l.getD j d)) = l.flatMap f := by
  induction l generalizing n with
  | nil =>
    simp only [List.getD_nil, hd, List.flatMap_nil]
    simp
  | cons x l ih =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at hn; omega⟩
    rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map, List.flatMap_cons]
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    rw [ih m (by simp at hn; omega)]

/-- The names of the predicates in the atoms of a formula, with repetitions. -/
def OneOrderOneSucc.relNames : Formula ℕ ℕ → List ℕ
  | .verum => []
  | .atom (.rel P _) => [P]
  | .atom _ => []
  | .neg φ => relNames φ
  | .and φ ψ => relNames φ ++ relNames ψ
  | .or φ ψ => relNames φ ++ relNames ψ
  | .ex _ φ => relNames φ
  | .all _ φ => relNames φ
  | .exGe _ _ φ => relNames φ

/-- The name of the predicate of an atom of `φ` is among the names of the predicates of `φ`. -/
theorem OneOrderOneSucc.mem_relNames {φ : Formula ℕ ℕ} {P : ℕ} {ts : List (Term ℕ)}
    (h : Atom.rel P ts ∈ φ.atoms) : P ∈ relNames φ := by
  induction φ with
  | verum => simp [Formula.atoms] at h
  | atom a =>
    simp only [Formula.atoms, Set.mem_singleton_iff] at h
    subst h
    simp [relNames]
  | neg φ ih => exact ih h
  | and φ ψ ih₁ ih₂ =>
    rcases h with h | h
    · exact List.mem_append_left _ (ih₁ h)
    · exact List.mem_append_right _ (ih₂ h)
  | or φ ψ ih₁ ih₂ =>
    rcases h with h | h
    · exact List.mem_append_left _ (ih₁ h)
    · exact List.mem_append_right _ (ih₂ h)
  | ex v φ ih => exact ih h
  | all v φ ih => exact ih h
  | exGe n v φ ih => exact ih h

/-- The names of the predicates of a formula, with repetitions, are at most as many as its
tokens. -/
theorem OneOrderOneSucc.length_relNames_le (φ : Formula ℕ ℕ) :
    (relNames φ).length ≤ (tokens φ).length := by
  induction φ with
  | verum => simp [relNames]
  | atom a => rcases a with _ | ⟨_ | _, _, _⟩ | _ <;> simp [relNames, tokens, atomTokens]
  | neg φ ih => simp only [relNames, tokens, List.length_cons]; omega
  | and φ ψ ih₁ ih₂ =>
    simp only [relNames, tokens, List.length_cons, List.length_append]; omega
  | or φ ψ ih₁ ih₂ =>
    simp only [relNames, tokens, List.length_cons, List.length_append]; omega
  | ex v φ ih => simp only [relNames, tokens, List.length_cons]; omega
  | all v φ ih => simp only [relNames, tokens, List.length_cons]; omega
  | exGe n v φ ih =>
    simp only [relNames, tokens, List.length_cons, List.length_append]; omega

/-- The name of a predicate of `φ` has fewer binary digits than `φ` has tokens. -/
theorem OneOrderOneSucc.bits_lt_of_mem_relNames {φ : Formula ℕ ℕ} {P : ℕ}
    (h : P ∈ relNames φ) : (Nat.bits P).length < (tokens φ).length := by
  induction φ with
  | verum => simp [relNames] at h
  | atom a =>
    rcases a with _ | ⟨_ | _, _, _⟩ | ⟨Q, ts⟩ <;> simp [relNames] at h
    subst h
    simp [tokens, atomTokens, numTokens]
  | neg φ ih => simp only [tokens, List.length_cons]; have := ih h; omega
  | and φ ψ ih₁ ih₂ =>
    simp only [tokens, List.length_cons, List.length_append]
    rcases List.mem_append.mp h with h | h
    · have := ih₁ h; omega
    · have := ih₂ h; omega
  | or φ ψ ih₁ ih₂ =>
    simp only [tokens, List.length_cons, List.length_append]
    rcases List.mem_append.mp h with h | h
    · have := ih₁ h; omega
    · have := ih₂ h; omega
  | ex v φ ih => simp only [tokens, List.length_cons]; have := ih h; omega
  | all v φ ih => simp only [tokens, List.length_cons]; have := ih h; omega
  | exGe n v φ ih =>
    simp only [tokens, List.length_cons, List.length_append]; have := ih h; omega

/-- The first match of a key among a list: if all matches carry the same word, it is found. -/
theorem OneOrderOneSucc.take_flatMap_match {ι : Type} (l : List ι) (key : ι → Word)
    (dat : ι → Word) (P₀ : ι) (h₀ : P₀ ∈ l) (hinj : ∀ P ∈ l, key P = key P₀ → dat P = dat P₀) :
    (l.flatMap (fun P => if key P = key P₀ then dat P else [])).take (dat P₀).length =
      dat P₀ := by
  induction l with
  | nil => simp at h₀
  | cons P l ih =>
    rw [List.flatMap_cons]
    by_cases hP : key P = key P₀
    · rw [if_pos hP, hinj P List.mem_cons_self hP]
      exact List.take_left' rfl
    · rw [if_neg hP, List.nil_append]
      have : P₀ ∈ l := by
        rcases List.mem_cons.mp h₀ with h | h
        · exact absurd (h ▸ rfl) hP
        · exact h
      exact ih this fun Q hQ => hinj Q (List.mem_cons_of_mem _ hQ)

/-- A list whose elements are all sent to words of length `E` is sent by `flatMap` to a word of
length `E` times its length. -/
theorem OneOrderOneSucc.length_flatMap_of_length_eq {α β : Type} (l : List α) (f : α → List β)
    (E : ℕ) (h : ∀ x ∈ l, (f x).length = E) : (l.flatMap f).length = l.length * E := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.flatMap_cons, List.length_append, h x List.mem_cons_self,
      ih fun y hy => h y (List.mem_cons_of_mem _ hy), List.length_cons, Nat.succ_mul,
      Nat.add_comm]

/-- The leading ones of `N` ones followed by a zero and a word `r` are the `N` ones. -/
theorem OneOrderOneSucc.takeWhile_ones (N : ℕ) (r : Word) :
    (List.replicate N true ++ false :: r).takeWhile id = List.replicate N true := by
  induction N with
  | zero => rfl
  | succ N ih => simp [List.replicate_succ, ih]

/-- The row of rank `r` among `N` elements: `r` ones, then zeros. -/
def OneOrderOneSucc.row (N r : ℕ) : Word := List.replicate r true ++ List.replicate (N - r) false

/-- For `r ≤ N`, the row of rank `r` among `N` elements has `N` bits. -/
theorem OneOrderOneSucc.length_row {N r : ℕ} (h : r ≤ N) : (row N r).length = N := by
  simp [row]
  omega

/-- The row of rank `r` has `r` ones. -/
theorem OneOrderOneSucc.count_row (N r : ℕ) : (row N r).count true = r := by
  simp [row, List.count_replicate]

/-- An entry: the key of the name of a predicate, then its unary and binary relations. -/
def OneOrderOneSucc.entry (L : ℕ) (dat : ℕ → Word) (P : ℕ) : Word := padKey L (Nat.bits P) ++ dat P

/-- The description of a structure with `N` elements: `N` ones and a zero, the rows of the
ranks `π`, and the entries of the predicates `names`. -/
def OneOrderOneSucc.descr (L N : ℕ) (π : ℕ → ℕ) (names : List ℕ) (dat : ℕ → Word) : Word :=
  List.replicate N true ++ false ::
    ((List.range N).flatMap (fun i => row N (π i)) ++ names.flatMap (entry L dat))

section Descr

variable {c : Word} {N : ℕ} {π : ℕ → ℕ} {names : List ℕ} {dat : ℕ → Word}

/-- The number of elements of the pair of `c` and the description of a structure with `N`
elements is `N`. -/
theorem OneOrderOneSucc.nOf_descr : nOf (pair c (descr c.length N π names dat)) = N := by
  rw [nOf, pairSnd_pair, descr, takeWhile_ones, List.length_replicate]

/-- Dropping the first `N + 1` letters of `N` ones followed by a zero and a word `r` leaves `r`. -/
theorem OneOrderOneSucc.drop_ones (r : Word) :
    (List.replicate N true ++ false :: r).drop (N + 1) = r := by
  induction N with
  | zero => rfl
  | succ N ih => simpa [List.replicate_succ] using ih

/-- The length of the first word of the pair of `c` and `s` is the length of `c`. -/
theorem OneOrderOneSucc.lOf_pair (c s : Word) : lOf (pair c s) = c.length := by
  rw [lOf, pairFst_pair]

variable (hπ : ∀ i < N, π i ≤ N) (hdat : ∀ P, (dat P).length = N + N * N)

include hπ in
/-- If every rank `π i` with `i < N` is at most `N`, then the rows of the ranks have `N * N`
bits. -/
theorem OneOrderOneSucc.length_rows :
    ((List.range N).flatMap (fun i => row N (π i))).length = N * N := by
  rw [length_flatMap_of_length_eq _ _ N fun i hi => length_row (hπ i (List.mem_range.mp hi)),
    List.length_range]

include hdat in
/-- If the relations `dat P` of every predicate have `N + N * N` bits, then the entry of a
predicate has `2 * c.length + (N + N * N)` bits. -/
theorem OneOrderOneSucc.length_entry (P : ℕ) :
    (entry c.length dat P).length = 2 * c.length + (N + N * N) := by
  rw [entry, List.length_append, length_padKey, hdat]

include hπ in
/-- If every rank `π i` with `i < N` is at most `N`, then the block of the ranks of the
described input is the list of the rows of the ranks `π`. -/
theorem OneOrderOneSucc.piBlock_descr :
    piBlock (pair c (descr c.length N π names dat)) =
      (List.range N).flatMap (fun i => row N (π i)) := by
  rw [piBlock, nOf_descr, pairSnd_pair, descr, drop_ones]
  exact List.take_left' (length_rows hπ)

include hπ in
/-- If every rank `π i` with `i < N` is at most `N`, then the block of the entries of the
described input is the list of the entries of the predicates `names`. -/
theorem OneOrderOneSucc.entBlock_descr :
    entBlock (pair c (descr c.length N π names dat)) = names.flatMap (entry c.length dat) := by
  rw [entBlock, nOf_descr, pairSnd_pair, descr, ← List.drop_drop, drop_ones]
  exact List.drop_left' (length_rows hπ)

/-- The length of an entry of the described input is `2 * c.length + (N + N * N)`. -/
theorem OneOrderOneSucc.entSize_descr :
    entSize (pair c (descr c.length N π names dat)) = 2 * c.length + (N + N * N) := by
  rw [entSize, nOf_descr, lOf_pair]

/-- Mapping with `flatMap` is mapping with `map` and then joining the lists. -/
theorem OneOrderOneSucc.flatMap_eq_flatten {α β : Type} (l : List α) (f : α → List β) :
    l.flatMap f = (l.map f).flatten := rfl

include hπ in
/-- If every rank `π i` with `i < N` is at most `N`, then the rank of `i < N` read off the
described input is `π i`. -/
theorem OneOrderOneSucc.rk_descr {i : ℕ} (hi : i < N) :
    rk (pair c (descr c.length N π names dat)) i = π i := by
  rw [rk, piBlock_descr hπ, nOf_descr, flatMap_eq_flatten,
    take_drop_flatten N _ (by simpa using fun j hj => length_row (hπ j hj))]
  simp [List.getD_eq_getElem?_getD, hi, count_row]

include hπ hdat in
/-- If every rank `π i` with `i < N` is at most `N` and the relations of every predicate have
`N + N * N` bits, then the entry number `j` of the described input is the entry of the `j`-th
predicate of `names`, and empty if there is none. -/
theorem OneOrderOneSucc.entryAt_descr (j : ℕ) :
    entryAt (pair c (descr c.length N π names dat)) j =
      (names.map (entry c.length dat)).getD j [] := by
  rw [entryAt, entBlock_descr hπ, entSize_descr, flatMap_eq_flatten,
    take_drop_flatten _ _ (by simpa using fun P _ => length_entry hdat P)]

include hπ hdat in
/-- If every rank `π i` with `i < N` is at most `N` and the relations of every predicate have
`N + N * N` bits, then the description has
`N + 1 + (N * N + names.length * (2 * c.length + (N + N * N)))` letters. -/
theorem OneOrderOneSucc.length_descr :
    (descr c.length N π names dat).length =
      N + 1 + (N * N + names.length * (2 * c.length + (N + N * N))) := by
  rw [descr, List.length_append, List.length_cons, List.length_append, length_rows hπ,
    length_flatMap_of_length_eq _ _ _ fun P _ => length_entry hdat P, List.length_replicate]
  omega

include hπ hdat in
/-- If every rank `π i` with `i < N` is at most `N`, the relations of every predicate have
`N + N * N` bits, `c` is not empty and the name of every predicate in `names` has at most
`c.length` binary digits, then the lookup of the key of a predicate `P` of `names` in the
described input gives its relations `dat P`. -/
theorem OneOrderOneSucc.lookup_descr (hL : 0 < c.length)
    (hnames : ∀ P ∈ names, (Nat.bits P).length ≤ c.length) {P : ℕ} (hP : P ∈ names) :
    lookup (pair c (descr c.length N π names dat)) (padKey c.length (Nat.bits P)) = dat P := by
  have hk : ([] : Word) ≠ padKey c.length (Nat.bits P) := by
    intro h
    have := length_padKey c.length (Nat.bits P)
    rw [← h, List.length_nil] at this
    omega
  have hn : (names.map (entry c.length dat)).length ≤ (descr c.length N π names dat).length := by
    rw [length_descr hπ hdat, List.length_map]
    have : names.length ≤ names.length * (2 * c.length + (N + N * N)) :=
      Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hr := flatMap_range_getD (names.map (entry c.length dat)) []
    (fun e => if e.take (2 * c.length) = padKey c.length (Nat.bits P) then
      e.drop (2 * c.length) else []) (by simp [hk]) _ hn
  have ht : ∀ Q, (entry c.length dat Q).take (2 * c.length) = padKey c.length (Nat.bits Q) :=
    fun Q => List.take_left' (length_padKey _ _)
  have hd : ∀ Q, (entry c.length dat Q).drop (2 * c.length) = dat Q :=
    fun Q => List.drop_left' (length_padKey _ _)
  rw [lookup, nOf_descr, lOf_pair, pairSnd_pair]
  simp only [entryAt_descr hπ hdat]
  rw [hr, List.flatMap_map]
  simp only [ht, hd]
  rw [← hdat P]
  refine take_flatMap_match names (fun Q => padKey c.length (Nat.bits Q)) dat P hP
    fun Q hQ h => ?_
  have h' := congrArg unpadKey h
  rw [unpadKey_padKey _ _ (hnames Q hQ), unpadKey_padKey _ _ (hnames P hP)] at h'
  rw [CodeFacts.nat_bits_injective h']

end Descr

open Classical in
/-- The table of every atom is right, if equality, the order, the successor and the
predicates are read right through the numbering `σ`. -/
theorem OneOrderOneSucc.atoms_right {B : Type} (𝔅 : Struct ℕ ℕ B) (z : Word) (σ : ℕ → B)
    (φ : Formula ℕ ℕ) (hφ : Simple φ) (hO : φ.ordSyms ⊆ O)
    (hpr : ∀ p ∈ φ.preds, p.2 = 1 ∨ p.2 = 2)
    (heq : ∀ a < nOf z, ∀ b < nOf z, σ a = σ b ↔ a = b)
    (hle : ∀ a < nOf z, ∀ b < nOf z, 𝔅.ord (.le 1) (σ a) (σ b) ↔ a ≤ b)
    (hsucc : ∀ a < nOf z, ∀ b < nOf z, 𝔅.ord (.succ 2) (σ a) (σ b) ↔ sBit z a b = true)
    (hrel₁ : ∀ P ∈ relNames φ, ∀ a < nOf z,
      relBit z (padKey (lOf z) (Nat.bits P)) a = decide (𝔅.rel P [σ a]))
    (hrel₂ : ∀ P ∈ relNames φ, ∀ a < nOf z, ∀ b < nOf z,
      relBit z (padKey (lOf z) (Nat.bits P)) (nOf z + (a * nOf z + b)) =
        decide (𝔅.rel P [σ a, σ b])) :
    ∀ α ∈ φ.atoms, ∀ a < nOf z, ∀ b < nOf z,
      atomBit (atomHead α) (atomTail α) z a b = decide (𝔅.HoldsAtom (asg (σ a) (σ b)) α) := by
  intro α hα a ha b hb
  have hidx : ∀ v, idxOf v a b < nOf z := fun v => idxOf_lt v ha hb
  have hvar := hφ.2 α hα
  refine Bool.eq_iff_iff.mpr ?_
  rw [decide_eq_true_eq]
  rcases α with ⟨s, t⟩ | ⟨o, s, t⟩ | ⟨P, ts⟩
  · obtain ⟨v₁, rfl⟩ := hvar s (by simp [Atom.terms])
    obtain ⟨v₂, rfl⟩ := hvar t (by simp [Atom.terms])
    have h₁ : var1 (atomTail (.eq (Term.var v₁) (Term.var v₂))) = v₁ := by
      cases v₁ <;> cases v₂ <;> rfl
    have h₂ : var2 (atomTail (.eq (Term.var v₁) (Term.var v₂))) = v₂ := by
      cases v₁ <;> cases v₂ <;> rfl
    simp only [atomHead, atomBit, h₁, h₂, decide_eq_true_eq, Struct.HoldsAtom, Struct.val,
      asg_idx σ]
    exact (heq _ (hidx v₁) _ (hidx v₂)).symm
  · obtain ⟨v₁, rfl⟩ := hvar s (by simp [Atom.terms])
    obtain ⟨v₂, rfl⟩ := hvar t (by simp [Atom.terms])
    have hv : ∀ n, varsOf (numTokens n ++ (termTokens (Term.var v₁ : Term ℕ) ++
        termTokens (Term.var v₂))) = [v₁, v₂] := by
      intro n
      rw [varsOf_numTokens]
      cases v₁ <;> cases v₂ <;> rfl
    have ho : o ∈ O := hO ⟨_, _, hα⟩
    cases o with
    | le i =>
      have hi : i = 1 := by simpa [O] using ho
      subst hi
      simp only [atomHead, atomBit, var1, var2, atomTail, hv, List.headD, List.tail,
        decide_eq_true_eq, Struct.HoldsAtom, Struct.val, asg_idx σ]
      exact (hle _ (hidx v₁) _ (hidx v₂)).symm
    | succ i =>
      have hi : i = 2 := by simpa [O] using ho
      subst hi
      simp only [atomHead, atomBit, var1, var2, atomTail, hv, List.headD, List.tail,
        Struct.HoldsAtom, Struct.val, asg_idx σ]
      exact (hsucc _ (hidx v₁) _ (hidx v₂)).symm
  · obtain ⟨vs, rfl⟩ := terms_vars ts hvar
    have hv : varsOf (atomTail (.rel P (vs.map Term.var))) = vs := by
      rw [atomTail, varsOf_numTokens, varsOf, List.filterMap_append]
      have h₀ : List.filterMap tokVar [Token.stop] = [] := rfl
      rw [h₀, List.append_nil]
      exact varsOf_vars vs
    have hd : digitsOf (atomTail (.rel P (vs.map Term.var))) = Nat.bits P := by
      rw [atomTail, digitsOf_numTokens]
    have hP : P ∈ relNames φ := mem_relNames hα
    have hlen : vs.length = 1 ∨ vs.length = 2 := by
      simpa using hpr (P, (vs.map Term.var).length) ⟨_, hα, rfl⟩
    simp only [atomHead, atomBit, var1, var2, hv, hd, Struct.HoldsAtom]
    rcases vs with _ | ⟨v₁, _ | ⟨v₂, _ | ⟨v₃, vs⟩⟩⟩
    · simp at hlen
    · simp [Struct.val, asg_idx σ, hrel₁ P hP _ (hidx v₁)]
    · simp [Struct.val, asg_idx σ, hrel₂ P hP _ (hidx v₁) _ (hidx v₂)]
    · simp at hlen

open Classical in
/-- The unary and the binary relation of a predicate, read through the numbering `σ`. -/
noncomputable def OneOrderOneSucc.dataOf {A : Type} (𝔄 : Struct ℕ ℕ A) (N : ℕ) (σ : ℕ → A)
    (P : ℕ) : Word :=
  (List.range N).map (fun i => decide (𝔄.rel P [σ i])) ++
    boolTable N (fun i j => decide (𝔄.rel P [σ i, σ j]))

section DataOf

variable {A : Type} (𝔄 : Struct ℕ ℕ A) (N : ℕ) (σ : ℕ → A) (P : ℕ)

/-- The relations of a predicate, read through `σ`, have `N + N * N` bits. -/
theorem OneOrderOneSucc.length_dataOf : (dataOf 𝔄 N σ P).length = N + N * N := by
  simp [dataOf, length_boolTable]

open Classical in
/-- For `a < N`, the bit `a` of the relations of `P` read through `σ` says whether `P` holds of
`σ a`. -/
theorem OneOrderOneSucc.getD_dataOf₁ {a : ℕ} (ha : a < N) :
    (dataOf 𝔄 N σ P).getD a false = decide (𝔄.rel P [σ a]) := by
  rw [dataOf, List.getD_append _ _ _ _ (by simpa using ha)]
  simp [List.getD_eq_getElem?_getD, ha]

open Classical in
/-- For `a, b < N`, the bit `N + (a * N + b)` of the relations of `P` read through `σ` says
whether `P` holds of `σ a` and `σ b`. -/
theorem OneOrderOneSucc.getD_dataOf₂ {a b : ℕ} (ha : a < N) (hb : b < N) :
    (dataOf 𝔄 N σ P).getD (N + (a * N + b)) false = decide (𝔄.rel P [σ a, σ b]) := by
  rw [dataOf, List.getD_append_right _ _ _ _ (by simp)]
  simp only [List.length_map, List.length_range, Nat.add_sub_cancel_left]
  exact getD_boolTable N _ ha hb

end DataOf

/-! ### Completeness: every finite structure meeting the three conditions is described -/

/-- Every finite non-empty structure with `N` elements, ordered with respect to `{⪯₁, S₂}`,
that meets the three conditions for the sentence `ψ` in Scott normal form with conjuncts `χ`
and `χ₁, …, χₘ` has a description `s` that the verifier accepts together with the code of
`ψ`. The length of `s` is at most `N + 1 + (N * N + L * (2 * L + (N + N * N)))`, where `L` is
the length of the code. -/
theorem OneOrderOneSucc.verifier_complete {m : ℕ} (χ : Formula ℕ ℕ) (χs : Fin m → Formula ℕ ℕ)
    (hnf : IsNormalForm O χ χs) (A : Type) [Fintype A] [Nonempty A] (𝔄 : Struct ℕ ℕ A)
    (hord : Ordered O 𝔄) (hte : TypesEntail 𝔄 χ)
    (hw : ∀ a, ∃ w : Fin m → A, Witnesses 𝔄 χs a w) :
    ∃ s : Word, s.length ≤ Fintype.card A + 1 + (Fintype.card A * Fintype.card A +
        (code (scott χ χs)).length * (2 * (code (scott χ χs)).length +
          (Fintype.card A + Fintype.card A * Fintype.card A))) ∧
      verifier (pair (code (scott χ χs)) s) = true := by
  classical
  set ψ := scott χ χs with hψ
  set c := code ψ with hc
  set N := Fintype.card A
  have hle₁ : IsLinOrd (𝔄.ord (.le 1)) := hord.1 1 (by simp [O])
  obtain ⟨le₂, hle₂, hS, -⟩ := hord.2 2 (by simp [O])
  set σ : ℕ → A := byRank hle₁
  set π : ℕ → ℕ := fun i => rank le₂ (σ i)
  have hπ : ∀ i < N, π i ≤ N := fun i _ => (rank_lt_card (le := le₂) _).le
  have hdat : ∀ P, (dataOf 𝔄 N σ P).length = N + N * N := fun P => length_dataOf 𝔄 N σ P
  have hL : 0 < c.length := by
    rw [hc, length_code_eq_five_mul]
    simp [hψ, scott, tokens]
  have hnames : ∀ P ∈ relNames ψ, (Nat.bits P).length ≤ c.length := fun P hP => by
    have := bits_lt_of_mem_relNames hP
    rw [hc, length_code_eq_five_mul]
    omega
  set s := descr c.length N π (relNames ψ) (dataOf 𝔄 N σ) with hs
  set z := pair c s
  have hnz : nOf z = N := nOf_descr
  have hlz : lOf z = c.length := lOf_pair c s
  have hrk : ∀ i < N, rk z i = rank le₂ (σ i) := fun i hi => rk_descr hπ hi
  have hσr : ∀ i < N, rank (𝔄.ord (.le 1)) (σ i) = i := fun i hi => rank_byRank hle₁ hi
  have heq : ∀ a < nOf z, ∀ b < nOf z, σ a = σ b ↔ a = b := by
    intro a ha b hb
    rw [hnz] at ha hb
    constructor
    · intro h
      rw [← hσr a ha, ← hσr b hb, h]
    · rintro rfl
      rfl
  have hle : ∀ a < nOf z, ∀ b < nOf z, 𝔄.ord (.le 1) (σ a) (σ b) ↔ a ≤ b := by
    intro a ha b hb
    rw [hnz] at ha hb
    rw [le_iff_rank hle₁, hσr a ha, hσr b hb]
  have hsucc : ∀ a < nOf z, ∀ b < nOf z, 𝔄.ord (.succ 2) (σ a) (σ b) ↔ sBit z a b = true := by
    intro a ha b hb
    rw [hnz] at ha hb
    rw [hS]
    simp only [sBit, Bool.and_eq_true, decide_eq_true_eq, all_range_eq, Bool.not_eq_true',
      Bool.and_eq_false_iff, decide_eq_false_iff_not, succOf, strict_iff_rank hle₂, not_exists,
      not_and, hnz, hrk a ha, hrk b hb]
    refine and_congr_right fun _ => ⟨fun h e he => ?_, fun h x hx => ?_⟩
    · rw [hrk e he]
      by_cases h' : rank le₂ (σ a) < rank le₂ (σ e)
      · exact Or.inr (h _ h')
      · exact Or.inl h'
    · obtain ⟨e, he, rfl⟩ : ∃ e < N, σ e = x :=
        ⟨rank _ x, rank_lt_card (le := 𝔄.ord (.le 1)) x, byRank_rank hle₁ x⟩
      rcases h e he with h' | h'
      · rw [hrk e he] at h'
        exact absurd hx h'
      · rwa [hrk e he] at h'
  have hrel₁ : ∀ P ∈ relNames ψ, ∀ a < nOf z,
      relBit z (padKey (lOf z) (Nat.bits P)) a = decide (𝔄.rel P [σ a]) := by
    intro P hP a ha
    rw [hnz] at ha
    rw [relBit, hlz, lookup_descr hπ hdat hL hnames hP, getD_dataOf₁ 𝔄 N σ P ha]
  have hrel₂ : ∀ P ∈ relNames ψ, ∀ a < nOf z, ∀ b < nOf z,
      relBit z (padKey (lOf z) (Nat.bits P)) (nOf z + (a * nOf z + b)) =
        decide (𝔄.rel P [σ a, σ b]) := by
    intro P hP a ha b hb
    rw [hnz] at ha hb ⊢
    rw [relBit, hlz, lookup_descr hπ hdat hL hnames hP, getD_dataOf₂ 𝔄 N σ P ha hb]
  refine ⟨s, ?_, ?_⟩
  · rw [hs, length_descr hπ hdat]
    have h₁ := length_relNames_le ψ
    have h₂ : (tokens ψ).length ≤ c.length := by
      rw [hc, length_code_eq_five_mul]
      omega
    have h₃ : (relNames ψ).length * (2 * c.length + (N + N * N)) ≤
        c.length * (2 * c.length + (N + N * N)) := Nat.mul_le_mul_right _ (h₁.trans h₂)
    omega
  · simp only [verifier, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨hnz ▸ Fintype.card_pos, ?_, ?_⟩
    · rw [injCheck_iff]
      intro a ha b hb h
      rw [hnz] at ha hb
      rw [hrk a ha, hrk b hb] at h
      have h' := rank_injective hle₂ h
      rw [← hσr a ha, ← hσr b hb, h']
    · have hsurj : ∀ x, ∃ i < nOf z, σ i = x :=
        fun x => ⟨rank _ x, hnz ▸ rank_lt_card (le := 𝔄.ord (.le 1)) x, byRank_rank hle₁ x⟩
      have hev := evalAll_code 𝔄 ψ s σ hsurj (simple_scott hnf)
        (atoms_right 𝔄 z σ ψ (simple_scott hnf) hnf.2.2.1.1.2 hnf.2.2.2.2 heq hle hsucc hrel₁
          hrel₂)
      rw [hev, all_boolTable]
      intro a _ b _
      rw [decide_eq_true_eq]
      exact (FormulaFacts.sat_scott_iff 𝔄 χ χs _).mpr ⟨hte, hw⟩

/-- The bound on the length of a description is polynomial:
`N + 1 + (N * N + L * (2 * L + (N + N * N)))` is at most `6 * (N + L + 1) ^ 4`. -/
theorem OneOrderOneSucc.length_bound (N L : ℕ) :
    N + 1 + (N * N + L * (2 * L + (N + N * N))) ≤ 6 * (N + L + 1) ^ 4 := by
  have h₁ : N + 1 ≤ N + L + 1 := by omega
  have h₂ : L ≤ N + L + 1 := by omega
  have h₃ : N ≤ N + L + 1 := by omega
  set M := N + L + 1
  have hM : 1 ≤ M := by omega
  have e₁ : N * N ≤ M * M := Nat.mul_le_mul h₃ h₃
  have e₂ : L * L ≤ M * M := Nat.mul_le_mul h₂ h₂
  have e₃ : L * N ≤ M * M := Nat.mul_le_mul h₂ h₃
  have e₄ : L * (N * N) ≤ M * (M * M) := Nat.mul_le_mul h₂ e₁
  have f₁ : M ≤ M ^ 4 := Nat.le_self_pow (by norm_num) M
  have f₂ : M * M ≤ M ^ 4 := by
    rw [← pow_two]
    exact Nat.pow_le_pow_right hM (by norm_num)
  have f₃ : M * (M * M) ≤ M ^ 4 := by
    rw [← pow_two, ← pow_succ']
    exact Nat.pow_le_pow_right hM (by norm_num)
  have : L * (2 * L + (N + N * N)) = 2 * (L * L) + L * N + L * (N * N) := by ring
  rw [this]
  omega

end Verifier

/-- The three conditions are checked by a verifier `V` computable in polynomial time, which
reads the code of a sentence in Scott normal form paired with a word `s`, meant as the
description of a structure. If `V` accepts, then some finite structure meets the three
conditions; and for every finite structure that meets them, `V` accepts some word `s` of length
polynomial in the number of elements and the length of the code of the sentence. No coding of
structures by words is fixed: an accepted `s` is tied to no particular structure.
Not in the paper: that a word `s` is guessed in place of the structure, and that the check
takes time polynomial in the length of this word and of the code of the sentence; the paper
says only that the three conditions are checked.

Paper: "that $\strA$ is ordered, that every realised $1$-type and $2$-type entails the
universal conjunct, and that every element has its $m$ witnesses."
Paper uses: none -/
theorem OneOrderOneSucc.step5 : ∃ (V : Word → Bool) (q : Polynomial ℕ),
    PolyTime (fun z : Word => [V z]) ∧
    (∀ {m : ℕ} (χ : Formula ℕ ℕ) (χs : Fin m → Formula ℕ ℕ), IsNormalForm O χ χs →
      ∀ s : Word, V (pair (code (scott χ χs)) s) = true →
        ∃ (A : Type) (_ : Finite A) (_ : Nonempty A) (𝔄 : Struct ℕ ℕ A),
          Ordered O 𝔄 ∧ TypesEntail 𝔄 χ ∧ ∀ a, ∃ w : Fin m → A, Witnesses 𝔄 χs a w) ∧
    (∀ {m : ℕ} (χ : Formula ℕ ℕ) (χs : Fin m → Formula ℕ ℕ), IsNormalForm O χ χs →
      ∀ (A : Type) [Finite A] [Nonempty A] (𝔄 : Struct ℕ ℕ A),
        Ordered O 𝔄 → TypesEntail 𝔄 χ → (∀ a, ∃ w : Fin m → A, Witnesses 𝔄 χs a w) →
        ∃ s : Word, s.length ≤ q.eval (Nat.card A + (code (scott χ χs)).length) ∧
          V (pair (code (scott χ χs)) s) = true) := by
  refine ⟨OneOrderOneSucc.verifier, Polynomial.C 6 * (Polynomial.X + 1) ^ 4,
    OneOrderOneSucc.polyTime_verifier,
    fun χ χs hnf s hV => OneOrderOneSucc.verifier_sound χ χs hnf s hV, ?_⟩
  intro m χ χs hnf A _ _ 𝔄 hord hte hw
  have : Fintype A := Fintype.ofFinite A
  obtain ⟨s, hlen, hV⟩ := OneOrderOneSucc.verifier_complete χ χs hnf A 𝔄 hord hte hw
  refine ⟨s, ?_, hV⟩
  rw [Nat.card_eq_fintype_card]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_one]
  exact hlen.trans (OneOrderOneSucc.length_bound _ _)

/-! ### The length of a certificate -/

/-- A power of two plus a number is at most a power of two. -/
theorem OneOrderOneSucc.two_pow_add_le (a b : ℕ) : 2 ^ a + b ≤ 2 ^ (a + b + 1) := by
  have h₁ : 2 ^ a ≤ 2 ^ (a + b) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h₂ : b ≤ 2 ^ (a + b) :=
    (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have h₃ : 2 ^ (a + b + 1) = 2 * 2 ^ (a + b) := by ring
  rw [h₃]
  omega

/-- A number plus a power of two is at most a power of two. -/
theorem OneOrderOneSucc.add_two_pow_le_two_pow_add (a b : ℕ) : a + 2 ^ b ≤ 2 ^ (a + b) := by
  have h₁ : a + 1 ≤ 2 ^ a := Nat.lt_two_pow_self
  have h₂ : 1 ≤ 2 ^ b := Nat.one_le_two_pow
  have h₃ : 2 ^ (a + b) = 2 ^ a * 2 ^ b := by ring
  rw [h₃]
  nlinarith [h₁, h₂]

/-- The procedure runs in nondeterministic exponential time. A certificate for a word `w`
consists of a word `y`, meant as a run of `T`, and of a word `s` for `V`; it is accepted if
`w` is the code of a sentence of `FO²[O]`, `y` is a run of `T` on `w`, that is, the length
of `y` is at most `T.bound` at the length of `w`, and `V` accepts the output of this run
paired with `s`. The accepted words are the codes of the finitely satisfiable sentences, and
for these a certificate of length exponential in the length of `w` exists.

Paper: "This yields the desired $\NExpTime$ procedure."
Paper uses: none -/
theorem OneOrderOneSucc.step6 (T : Procedure) (c d e : ℕ) (V : Word → Bool)
    (q : Polynomial ℕ)
    (hfrag : problem (FO2 O : Set (Formula ℕ ℕ)) ∈ P)
    (haccept : ∀ φ : Formula ℕ ℕ, φ ∈ (FO2 O : Set (Formula ℕ ℕ)) → FinSat O φ →
      ∃ (y : Word) (ψ : Formula ℕ ℕ), T.IsRun (code φ) y ∧ T.output (code φ) y = code ψ ∧
        InNormalForm O ψ ∧ ψ.size ≤ c * φ.size ^ d ∧
        ∃ (A : Type) (_ : Finite A) (_ : Nonempty A) (𝔄 : Struct ℕ ℕ A),
          Ordered O 𝔄 ∧ 𝔄.Models ψ ∧ Nat.card A ≤ 2 ^ (e * ψ.size))
    (hsound : ∀ φ : Formula ℕ ℕ, φ ∈ (FO2 O : Set (Formula ℕ ℕ)) →
      ∀ y : Word, T.IsRun (code φ) y →
        ∃ ψ : Formula ℕ ℕ, T.output (code φ) y = code ψ ∧ InNormalForm O ψ ∧
          (FinSat O ψ → FinSat O φ))
    (hV : PolyTime (fun z : Word => [V z]))
    (hVsound : ∀ ψ : Formula ℕ ℕ, InNormalForm O ψ → ∀ s : Word,
      V (pair (code ψ) s) = true → FinSat O ψ)
    (hVcomplete : ∀ ψ : Formula ℕ ℕ, InNormalForm O ψ →
      ∀ (A : Type) [Finite A] [Nonempty A] (𝔄 : Struct ℕ ℕ A), Ordered O 𝔄 → 𝔄.Models ψ →
        ∃ s : Word, s.length ≤ q.eval (Nat.card A + (code ψ).length) ∧
          V (pair (code ψ) s) = true) :
    finSatProblem O ∈ NEXPTIME := by
  classical
  open Lax238815Proofs.PolyTimeBasics Lax238815Proofs.PolyTimeClosure
    Lax238815Proofs.PolyTimeIteration Polynomial in
  -- the verifier: the input is the code of a sentence of the fragment, the first part of
  -- the certificate is a run, and `V` accepts the output of the run with the second part
  let L : Language := problem (FO2 O : Set (Formula ℕ ℕ))
  let W : Word → Bool := fun z =>
    decide (pairFst z ∈ L) &&
      (decide ((pairFst (pairSnd z)).length ≤
          (List.replicate (T.bound.eval (pairFst z).length) ()).length) &&
        V (pair (T.compute (pair (pairFst z) (pairFst (pairSnd z)))) (pairSnd (pairSnd z))))
  have hW : PolyTime (fun z : Word => [W z]) := by
    have h₁ : PolyTime (fun z : Word => [decide (pairFst z ∈ L)]) :=
      (polyTime_comp polyTime_pairFst (polyTime_decide_of_mem_P hfrag) :)
    have hy : PolyTime (fun z : Word => pairFst (pairSnd z)) :=
      polyTime_pairFst_comp polyTime_pairSnd
    have h₂ : PolyTime (fun z : Word => [decide ((pairFst (pairSnd z)).length ≤
        (List.replicate (T.bound.eval (pairFst z).length) ()).length)]) :=
      polyTime_decide_length_le hy (polyTime_replicate_eval_comp polyTime_pairFst T.bound ())
    have hout : PolyTime (fun z : Word => T.compute (pair (pairFst z) (pairFst (pairSnd z)))) :=
      (polyTime_comp (polyTime_pair polyTime_pairFst hy) T.polyTime :)
    have h₃ : PolyTime (fun z : Word =>
        [V (pair (T.compute (pair (pairFst z) (pairFst (pairSnd z)))) (pairSnd (pairSnd z)))]) :=
      (polyTime_comp (polyTime_pair hout (polyTime_pairSnd_comp polyTime_pairSnd)) hV :)
    exact SpaceBridge.polyTime_test_and h₁ (SpaceBridge.polyTime_test_and h₂ h₃)
  -- the length of the output of a run
  obtain ⟨r, hr⟩ := polyTime_length_le T.polyTime
  -- the exponent of the bound on the length of a certificate
  let p : Polynomial ℕ := C 2 * T.bound + C 1 + C (q.eval 1) +
    (C (e * c) * X ^ d + r.comp (C 2 * X + T.bound + C 1) + C 1) * C q.natDegree
  have hmem := TimeBridge.nexptime_of_verifier p W hW
  have hset : finSatProblem O =
      {w : Word | ∃ z : Word, z.length ≤ 2 ^ p.eval w.length ∧ W (pair w z) = true} := by
    ext w
    constructor
    · rintro ⟨φ, ⟨hφ, hsat⟩, rfl⟩
      obtain ⟨y, ψ, hy, hout, hnf, hsize, A, hA, hA', 𝔄, hord, hmod, hcard⟩ :=
        haccept φ hφ hsat
      obtain ⟨s, hs, hVs⟩ := hVcomplete ψ hnf A 𝔄 hord hmod
      refine ⟨pair y s, ?_, ?_⟩
      · -- the length of the certificate
        have hy' : y.length ≤ T.bound.eval (code φ).length := hy
        have hψlen : (code ψ).length ≤
            r.eval (2 * (code φ).length + T.bound.eval (code φ).length + 1) := by
          rw [← hout]
          refine (hr _).trans (Lax434930Proofs.PolynomialComposition.eval_mono r ?_)
          rw [Lax434930Proofs.Certificates.pair_length]
          omega
        have hφsize : φ.size ≤ (code φ).length := TokenReading.size_le_length_code φ
        have hcard' : Nat.card A ≤ 2 ^ (e * c * (code φ).length ^ d) := by
          refine hcard.trans (Nat.pow_le_pow_right (by norm_num) ?_)
          rw [mul_assoc]
          exact Nat.mul_le_mul_left e
            (hsize.trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_left hφsize d)))
        have hs' : s.length ≤ 2 ^ (q.eval 1 + (e * c * (code φ).length ^ d +
            r.eval (2 * (code φ).length + T.bound.eval (code φ).length + 1) + 1) *
              q.natDegree) := by
          refine hs.trans ((Lax434930Proofs.PolynomialComposition.eval_mono q
            ((Nat.add_le_add hcard' hψlen).trans (two_pow_add_le _ _))).trans ?_)
          exact TimeBridge.eval_two_pow_le q _
        rw [Lax434930Proofs.Certificates.pair_length]
        have hp : p.eval (code φ).length = 2 * T.bound.eval (code φ).length + 1 + q.eval 1 +
            (e * c * (code φ).length ^ d +
              r.eval (2 * (code φ).length + T.bound.eval (code φ).length + 1) + 1) *
                q.natDegree := by
          simp [p, Polynomial.eval_comp]
        rw [hp]
        refine le_trans ?_ (le_trans
          (add_two_pow_le_two_pow_add (2 * T.bound.eval (code φ).length + 1)
          (q.eval 1 + (e * c * (code φ).length ^ d +
            r.eval (2 * (code φ).length + T.bound.eval (code φ).length + 1) + 1) *
              q.natDegree)) (le_of_eq (by ring_nf)))
        omega
      · -- the verifier accepts
        have h₁ : pairFst (pair (code φ) (pair y s)) ∈ L := by
          rw [pairFst_pair]
          exact ⟨φ, hφ, rfl⟩
        have h₂ : (pairFst (pairSnd (pair (code φ) (pair y s)))).length ≤
            (List.replicate
              (T.bound.eval (pairFst (pair (code φ) (pair y s))).length) ()).length := by
          rw [pairSnd_pair, pairFst_pair, pairFst_pair, List.length_replicate]
          exact hy
        have h₃ : V (pair (T.compute (pair (pairFst (pair (code φ) (pair y s)))
            (pairFst (pairSnd (pair (code φ) (pair y s))))))
              (pairSnd (pairSnd (pair (code φ) (pair y s))))) = true := by
          rw [pairSnd_pair, pairFst_pair, pairFst_pair, pairSnd_pair]
          have : T.compute (pair (code φ) y) = code ψ := hout
          rw [this]
          exact hVs
        simp only [W, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨h₁, h₂, h₃⟩
    · rintro ⟨z, -, hz⟩
      simp only [W, Bool.and_eq_true, decide_eq_true_eq, pairFst_pair, pairSnd_pair,
        List.length_replicate] at hz
      obtain ⟨⟨φ, hφ, rfl⟩, hy, hVz⟩ := hz
      obtain ⟨ψ, hout, hnf, hback⟩ := hsound φ hφ (pairFst z) hy
      have hout' : T.compute (pair (code φ) (pairFst z)) = code ψ := hout
      rw [hout'] at hVz
      exact ⟨φ, ⟨hφ, hback (hVsound ψ hnf _ hVz)⟩, rfl⟩
  rw [hset]
  exact hmem

/--
---
conclusion: Lax238815.OneOrderOneSucc.one_order_one_succ
assumptions:
  - Lax238815.TwoVariableHardness.two_variable_hardness
  - Lax238815.Scott.scott
  - Lax238815.ExpModel.exp_model
  - Lax238815.ThreeConditions.three_conditions
---
Hardness is inherited from `FO²`. For membership, a nondeterministic procedure guesses an
output `ψ` of the reduction to Scott normal form and a structure of size `2 ^ O(|ψ|)`, which
suffices by the exponential-model property, and checks the three conditions under which the
structure is a model of `ψ`.
-/
theorem OneOrderOneSucc :
    Complete NEXPTIME (finSatProblem {OrdSym.le 1, OrdSym.succ 2}) := by
  -- paper: "Hardness comes from FO²;"
  have hhard : Hard NEXPTIME (finSatProblem O) := Lax238815Proofs.OneOrderOneSucc.step1
  -- not in the paper: a machine is given a word, and whether the word is the code of a
  -- sentence of FO²[{⪯₁, S₂}] is decided in polynomial time
  have hfrag : problem (FO2 O : Set (Formula ℕ ℕ)) ∈ P :=
    Lax238815Proofs.OneOrderOneSucc.fragment_mem_P
  -- paper: "Given φ ∈ FO²[{⪯₁, S₂}], we guess an output ψ of the procedure from Fact 2.1,"
  obtain ⟨T, c, d, hscott⟩ := Lax238815Proofs.OneOrderOneSucc.step2
  -- paper: "then a structure 𝔄 of size 2^{O(|ψ|)} (Lemma 3.2 for ψ),"
  obtain ⟨e, hexp⟩ := Lax238815Proofs.OneOrderOneSucc.step3
  -- paper: "and accept whenever 𝔄 ⊨ ψ."
  -- a finitely satisfiable sentence is accepted, with a structure of the stated size
  have haccept : ∀ φ : Formula ℕ ℕ, φ ∈ (FO2 O : Set (Formula ℕ ℕ)) → FinSat O φ →
      ∃ (y : Word) (ψ : Formula ℕ ℕ), T.IsRun (code φ) y ∧ T.output (code φ) y = code ψ ∧
        InNormalForm O ψ ∧ ψ.size ≤ c * φ.size ^ d ∧
        ∃ (A : Type) (_ : Finite A) (_ : Nonempty A) (𝔄 : Struct ℕ ℕ A),
          Ordered O 𝔄 ∧ 𝔄.Models ψ ∧ Nat.card A ≤ 2 ^ (e * ψ.size) := by
    intro φ hφ hsat
    obtain ⟨y, ψ, hy, hout, hψ⟩ := (hscott φ hφ).2.mp hsat
    obtain ⟨ψ', hout', hnf, hsize⟩ := (hscott φ hφ).1 y hy
    -- not in the paper: the two parts of Fact 2.1 each name a sentence coded by the output
    -- of the run `y`; they are equal, as a word is the code of at most one sentence
    have heq : ψ' = ψ := CodeFacts.code_injective (hout'.symm.trans hout)
    rw [heq] at hnf hsize
    exact ⟨y, ψ, hy, hout, hnf, hsize, hexp ψ hnf hψ⟩
  -- an accepted sentence is finitely satisfiable
  have hsound : ∀ φ : Formula ℕ ℕ, φ ∈ (FO2 O : Set (Formula ℕ ℕ)) →
      ∀ y : Word, T.IsRun (code φ) y →
        ∃ ψ : Formula ℕ ℕ, T.output (code φ) y = code ψ ∧ InNormalForm O ψ ∧
          (FinSat O ψ → FinSat O φ) := by
    intro φ hφ y hy
    obtain ⟨ψ, hout, hnf, _⟩ := (hscott φ hφ).1 y hy
    exact ⟨ψ, hout, hnf, fun hψ => (hscott φ hφ).2.mpr ⟨y, ψ, hy, hout, hψ⟩⟩
  -- paper: "For this we check, as in the preliminaries, that 𝔄 is ordered, that every
  -- realised 1-type and 2-type entails the universal conjunct, and that every element has
  -- its m witnesses."
  -- not in the paper: a word `s` is guessed in place of the structure; the check is a
  -- verifier `V` of words, computable in polynomial time, and for every finite structure
  -- that meets the three conditions, `V` accepts the code of the sentence paired with some
  -- `s` of length polynomial in the number of elements and the length of the code
  obtain ⟨V, q, hV, hVthree, hVall⟩ := Lax238815Proofs.OneOrderOneSucc.step5
  -- if the check accepts the code of ψ paired with some word, then ψ has a finite ordered
  -- model
  have hVsound : ∀ ψ : Formula ℕ ℕ, InNormalForm O ψ → ∀ s : Word,
      V (pair (code ψ) s) = true → FinSat O ψ := by
    rintro ψ ⟨m, χ, χs, hnf, rfl⟩ s hs
    obtain ⟨A, hA, hA', 𝔄, hthree⟩ := hVthree χ χs hnf s hs
    exact ⟨A, hA, hA', 𝔄,
      (@Lax238815Proofs.OneOrderOneSucc.step4 A hA hA' m χ χs hnf 𝔄).mpr hthree⟩
  -- for every finite ordered model of ψ, the check accepts the code of ψ paired with some
  -- word of length polynomial in the number of elements of the model and the length of the
  -- code
  have hVcomplete : ∀ ψ : Formula ℕ ℕ, InNormalForm O ψ →
      ∀ (A : Type) [Finite A] [Nonempty A] (𝔄 : Struct ℕ ℕ A), Ordered O 𝔄 → 𝔄.Models ψ →
        ∃ s : Word, s.length ≤ q.eval (Nat.card A + (code ψ).length) ∧
          V (pair (code ψ) s) = true := by
    rintro ψ ⟨m, χ, χs, hnf, rfl⟩ A hA hA' 𝔄 hord hmod
    obtain ⟨hord', htypes, hwit⟩ :=
      (Lax238815Proofs.OneOrderOneSucc.step4 χ χs hnf 𝔄).mp ⟨hord, hmod⟩
    exact hVall χ χs hnf A 𝔄 hord' htypes hwit
  -- paper: "This yields the desired NExpTime procedure."
  have hmem : finSatProblem O ∈ NEXPTIME :=
    Lax238815Proofs.OneOrderOneSucc.step6 T c d e V q hfrag haccept hsound hV hVsound
      hVcomplete
  exact ⟨hmem, hhard⟩

end Lax238815Proofs
