import Lax238815.DecisionProblems
import Lax238815.PolynomialTime
import Lax238815Proofs.CodeFacts
import Lax238815Proofs.CodeRecogniser
import Lax238815Proofs.FormulaFacts
import Lax238815Proofs.PolyTimeBasics
import Lax238815Proofs.PolyTimeClosure
import Lax238815Proofs.PolyTimeIteration
import Lax238815Proofs.InvarianceReduction
import Lax238815Proofs.StepsOnTokens

/-!
# Finite satisfiability problems for nested sets of distinguished symbols

For sets `O ⊆ O'` of distinguished symbols, a sentence whose distinguished symbols belong to
`O` is a sentence of `FO²[O']`, and it has a finite model that is ordered with respect to `O`
if and only if it has one that is ordered with respect to `O'`: the symbols of `O'` outside
`O` are interpreted by linear orders and by their successor relations. On codes, the problems
are compared by reductions that keep the codes of the sentences of the smaller problem and
send every other word that a test rejects to the code of `¬⊤`, a no-instance. The facts:

* `ordered_mono`, `fo2_mono`, `finSat_iff_of_subset`: orderedness is antitone in the set of
  distinguished symbols, `FO²[O]` is monotone in it, and finite satisfiability does not depend
  on distinguished symbols that do not occur;
* `reduces_of_test`: a test computable in polynomial time that accepts the codes of the
  members of a set `S` of sentences, and on whose accepted codes `S` and `T` agree, gives a
  reduction of the problem of `S` to the problem of `T`, provided that some word is a
  no-instance of the second;
* `kindTest`, `kindTest_code_iff`, `polyTime_kindTest`: the test whether a word has no token of
  a forbidden kind of distinguished symbol (`⪯` or `S`), and what it says on codes (on tokens:
  `all_tokens_kindTest_iff`);
* `unaryTest`, `unaryTest_code_iff`, `polyTime_unaryTest`: the test whether a word is the code
  of a sentence without counting quantifiers or constants, all of whose predicates are unary;
* `reduces_finSat_of_subset`, `reduces_unaryFinSat_of_subset`: for `O ⊆ O'` such that a
  symbol of `O'` is in `O` exactly if its kind is not forbidden, the problems for `O` reduce to
  those for `O'`, with or without the restriction to unary auxiliary symbols;
* `reduces_unaryFinSat_finSat`: the restriction to unary auxiliary symbols reduces to the
  unrestricted problem.

The splitting of a word into tokens and its computability in polynomial time are those of
`Lax238815Proofs.StepsOnTokens` (`dec`, `dec_code`, `pt_dec`). The stack machine that
recognises the good formulas, run on words in polynomial time, is the one of
`Lax238815Proofs.CodeRecogniser`. The truth of a formula as a function of the truth of its
atoms is `Lax238815Proofs.FormulaFacts.sat_congr_atoms`, and the linear orders of finite types
are those of `Lax238815Proofs.InvarianceReduction`. The closure of `NExpTime` under
polynomial-time reductions, with which these reductions are used, is
`Lax238815Proofs.NexptimeClosure.mem_NEXPTIME_of_reduces`.
-/

namespace Lax238815Proofs.SymbolFilters

open Lax434930.PolynomialTime
open Lax238815.Syntax Lax238815.Semantics Lax238815.OrderedStructures
open Lax238815.SentenceCodes Lax238815.DecisionProblems Lax238815.PolynomialTime
open Lax238815Proofs.CodeFacts

attribute [local instance] StepsOnTokens.tokFintype

/-! ### Orderedness and finite satisfiability -/

section Semantics

variable {ν κ : Type}

/-- A structure that is ordered with respect to a set of distinguished symbols is ordered with
respect to each of its subsets. -/
theorem ordered_mono {A : Type} {O O' : Set OrdSym} (hO : O ⊆ O') {𝔄 : Struct ν κ A}
    (h : Ordered O' 𝔄) : Ordered O 𝔄 := by
  refine ⟨fun i hi => h.1 i (hO hi), fun i hi => ?_⟩
  obtain ⟨le, hle, hs, hl⟩ := h.2 i (hO hi)
  exact ⟨le, hle, hs, fun hli => hl (hO hli)⟩

/-- A sentence of `FO²[O]` is a sentence of `FO²[O']` for every `O' ⊇ O`. -/
theorem fo2_mono {O O' : Set OrdSym} (hO : O ⊆ O') {φ : Formula ν κ}
    (hφ : φ ∈ (FO2 O : Set (Formula ν κ))) : φ ∈ (FO2 O' : Set (Formula ν κ)) :=
  ⟨⟨hφ.1.1, hφ.1.2.trans hO⟩, hφ.2⟩

/-- The interpretation of `⪯ᵢ` in the expansion: that of `𝔄` if `⪯ᵢ ∈ O`; otherwise the linear
order whose successor relation `𝔄` gives to `Sᵢ` if `Sᵢ ∈ O`, and `L` if not. -/
noncomputable def leOf {A : Type} {O : Set OrdSym} (𝔄 : Struct ν κ A) (h : Ordered O 𝔄)
    (L : A → A → Prop) (i : ℕ) : A → A → Prop :=
  open Classical in
  if OrdSym.le i ∈ O then 𝔄.ord (.le i)
  else if hs : OrdSym.succ i ∈ O then Classical.choose (h.2 i hs) else L

/-- The expansion of a structure that is ordered with respect to `O`: the symbols of `O` keep
their interpretation, `⪯ᵢ ∉ O` is interpreted by `leOf`, and `Sᵢ ∉ O` by the successor
relation of the interpretation of `⪯ᵢ`. -/
noncomputable def expand {A : Type} {O : Set OrdSym} (𝔄 : Struct ν κ A) (h : Ordered O 𝔄)
    (L : A → A → Prop) : Struct ν κ A :=
  open Classical in
  { rel := 𝔄.rel
    const := 𝔄.const
    ord := fun o => match o with
      | .le i => leOf 𝔄 h L i
      | .succ i => if OrdSym.succ i ∈ O then 𝔄.ord (.succ i) else succOf (leOf 𝔄 h L i) }

/-- The interpretation of `⪯ᵢ` in the expansion is a linear order. -/
theorem isLinOrd_leOf {A : Type} {O : Set OrdSym} (𝔄 : Struct ν κ A) (h : Ordered O 𝔄)
    {L : A → A → Prop} (hL : IsLinOrd L) (i : ℕ) : IsLinOrd (leOf 𝔄 h L i) := by
  classical
  unfold leOf
  split_ifs with hl hs
  · exact h.1 i hl
  · exact (Classical.choose_spec (h.2 i hs)).1
  · exact hL

/-- The expansion is ordered with respect to every set of distinguished symbols. -/
theorem ordered_expand {A : Type} {O : Set OrdSym} (𝔄 : Struct ν κ A) (h : Ordered O 𝔄)
    {L : A → A → Prop} (hL : IsLinOrd L) (O' : Set OrdSym) : Ordered O' (expand 𝔄 h L) := by
  classical
  refine ⟨fun i _ => isLinOrd_leOf 𝔄 h hL i, fun i _ => ⟨leOf 𝔄 h L i,
    isLinOrd_leOf 𝔄 h hL i, ?_, fun _ => rfl⟩⟩
  change (if OrdSym.succ i ∈ O then 𝔄.ord (.succ i) else succOf (leOf 𝔄 h L i)) =
    succOf (leOf 𝔄 h L i)
  split_ifs with hs
  · obtain ⟨le, -, hsl, hl⟩ := h.2 i hs
    by_cases hli : OrdSym.le i ∈ O
    · have he : leOf 𝔄 h L i = 𝔄.ord (.le i) := if_pos hli
      rw [he, hsl, hl hli]
    · have he : leOf 𝔄 h L i = Classical.choose (h.2 i hs) := by
        unfold leOf
        rw [if_neg hli, dif_pos hs]
      rw [he]
      exact (Classical.choose_spec (h.2 i hs)).2.1
  · rfl

/-- The expansion interprets every symbol of `O` as the structure does. -/
theorem expand_ord {A : Type} {O : Set OrdSym} (𝔄 : Struct ν κ A) (h : Ordered O 𝔄)
    (L : A → A → Prop) {o : OrdSym} (ho : o ∈ O) : (expand 𝔄 h L).ord o = 𝔄.ord o := by
  classical
  cases o with
  | le i => exact if_pos ho
  | succ i => exact if_pos ho

/-- For `O ⊆ O'`, a formula whose distinguished symbols belong to `O` has a finite model that is
ordered with respect to `O` if and only if it has one that is ordered with respect to `O'`. -/
theorem finSat_iff_of_subset {O O' : Set OrdSym} (hO : O ⊆ O') {φ : Formula ν κ}
    (hφ : φ.ordSyms ⊆ O) : FinSat O φ ↔ FinSat O' φ := by
  constructor
  · rintro ⟨A, hfin, hne, 𝔄, hord, hmod⟩
    obtain ⟨L, hL, -⟩ := Lax238815Proofs.InvarianceReduction.exists_linOrd_max hne.some
    have hval : ∀ g : Var → A, (expand 𝔄 hord L).val g = 𝔄.val g :=
      fun g => funext fun t => by cases t <;> rfl
    refine ⟨A, hfin, hne, expand 𝔄 hord L, ordered_expand 𝔄 hord hL O', fun g => ?_⟩
    refine (Lax238815Proofs.FormulaFacts.sat_congr_atoms _ 𝔄 φ (fun a ha g => ?_)
      g).2 (hmod g)
    cases a with
    | eq s t => simp only [Struct.HoldsAtom, hval]
    | rel P ts =>
      simp only [Struct.HoldsAtom, hval]
      rfl
    | ord o s t =>
      simp only [Struct.HoldsAtom, hval, expand_ord 𝔄 hord L (hφ ⟨s, t, ha⟩)]
  · rintro ⟨A, hfin, hne, 𝔄, hord, hmod⟩
    exact ⟨A, hfin, hne, 𝔄, ordered_mono hO hord, hmod⟩

/-- The sentence `¬⊤` has no finite ordered model. -/
theorem not_finSat_falsum (O : Set OrdSym) : ¬ FinSat O (Formula.neg .verum : Formula ν κ) := by
  rintro ⟨A, -, hne, 𝔄, -, hmod⟩
  exact hmod (fun _ => hne.some) trivial

end Semantics

/-! ### Reductions by a test on words -/

/-- The no-instance: the code of `¬⊤`. -/
def noInstance : Word := code (Formula.neg .verum)

/-- A test computable in polynomial time that accepts the codes of the members of `S`, and on
whose accepted codes `S` and `T` agree, gives a reduction of the problem of `S` to the problem of
`T` if some word is a no-instance of the second: an accepted word is kept, and every other word is
sent to the no-instance. -/
theorem reduces_of_test {S T : Set (Formula ℕ ℕ)} {χ : Word → Word} (hχ : PolyTime χ)
    {z : Word} (hz : z ∉ problem T) (hS : ∀ φ ∈ S, χ (code φ) = [true])
    (hST : ∀ φ, χ (code φ) = [true] → (φ ∈ S ↔ φ ∈ T)) : Reduces (problem S) (problem T) := by
  refine ⟨fun w => if χ w = [true] then w else z,
    Lax238815Proofs.PolyTimeClosure.polyTime_cond hχ Lax238815Proofs.PolyTimeBasics.polyTime_id
      (Lax238815Proofs.PolyTimeBasics.polyTime_const z), fun w => ?_⟩
  constructor
  · rintro ⟨φ, hφ, rfl⟩
    have hc := hS φ hφ
    simp only [hc, if_true]
    exact mem_problem_code.2 ((hST φ hc).1 hφ)
  · intro hw
    by_cases hc : χ w = [true]
    · simp only [hc, if_true] at hw
      obtain ⟨φ, rfl, hφ⟩ := mem_problem_iff.1 hw
      exact mem_problem_code.2 ((hST φ hc).2 hφ)
    · simp only [hc, if_false] at hw
      exact absurd hw hz

/-- The no-instance is not in the finite satisfiability problem. -/
theorem noInstance_not_mem_finSat (O : Set OrdSym) : noInstance ∉ finSatProblem O := by
  intro h
  obtain ⟨φ, hφ, he⟩ := h
  have hφ' : φ = Formula.neg .verum := code_injective he
  subst hφ'
  exact not_finSat_falsum O hφ.2

/-- The no-instance is not in the restricted finite satisfiability problem. -/
theorem noInstance_not_mem_unaryFinSat (O : Set OrdSym) : noInstance ∉ unaryFinSatProblem O := by
  intro h
  obtain ⟨φ, hφ, he⟩ := h
  have hφ' : φ = Formula.neg .verum := code_injective he
  subst hφ'
  exact not_finSat_falsum O hφ.2.2

/-! ### The test on the kinds of distinguished symbols -/

/-- Whether the kind of a distinguished symbol is forbidden: `⪯ᵢ` if `bl` holds, `Sᵢ` if `bs`
holds. -/
def forbidden (bl bs : Bool) : OrdSym → Bool
  | .le _ => bl
  | .succ _ => bs

/-- Whether a token is the token of a forbidden kind of distinguished symbol. -/
def kindToken (bl bs : Bool) : Token → Bool
  | .le => bl
  | .succ => bs
  | _ => false

/-- The test whether no token of a word is the token of a forbidden kind. -/
def kindTest (bl bs : Bool) (w : Word) : Word :=
  [(Lax238815Proofs.StepsOnTokens.dec w).all fun t => !kindToken bl bs t]

/-- The test on the kinds is computable in polynomial time. -/
theorem polyTime_kindTest (bl bs : Bool) : PolyTime (kindTest bl bs) := by
  exact Lax238815Proofs.PolyTimeBasics.polyTime_comp Lax238815Proofs.StepsOnTokens.pt_dec
    (Lax238815Proofs.PolyTimeIteration.polyTime_all fun t => !kindToken bl bs t)

/-- The tokens of a number are not of a forbidden kind. -/
theorem all_numTokens (bl bs : Bool) (n : ℕ) :
    (numTokens n).all (fun t => !kindToken bl bs t) = true := by
  simp only [numTokens, List.all_append, List.all_map, List.all_cons, List.all_nil,
    Bool.and_true, Bool.and_eq_true, List.all_eq_true]
  refine ⟨fun b _ => ?_, rfl⟩
  cases b <;> rfl

/-- The tokens of a term are not of a forbidden kind. -/
theorem all_termTokens (bl bs : Bool) (t : Term ℕ) :
    (termTokens t).all (fun t => !kindToken bl bs t) = true := by
  cases t with
  | var v => cases v <;> rfl
  | const c =>
    simp only [termTokens, List.all_cons, all_numTokens, Bool.and_true]
    rfl

/-- The tokens of a list of terms are not of a forbidden kind. -/
theorem all_flatMap_termTokens (bl bs : Bool) (ts : List (Term ℕ)) :
    (ts.flatMap termTokens).all (fun t => !kindToken bl bs t) = true := by
  simp only [List.all_flatMap, List.all_eq_true]
  exact fun t _ => List.all_eq_true.1 (all_termTokens bl bs t)

/-- No token of a formula is of a forbidden kind exactly if no atom of it has a distinguished
symbol of a forbidden kind. -/
theorem all_tokens_iff_atoms (bl bs : Bool) (φ : Formula ℕ ℕ) :
    (tokens φ).all (fun t => !kindToken bl bs t) = true ↔
      ∀ o s t, Atom.ord o s t ∈ φ.atoms → forbidden bl bs o = false := by
  have hv : ∀ v : Var, kindToken bl bs (varToken v) = false := fun v => by cases v <;> rfl
  induction φ with
  | verum => simp [tokens, Formula.atoms, kindToken]
  | atom a =>
    cases a with
    | eq s t =>
      simp only [tokens, atomTokens, List.all_cons, List.all_append, all_termTokens]
      simp [Formula.atoms, kindToken]
    | ord o s t =>
      have key : (atomTokens (.ord o s t)).all (fun t => !kindToken bl bs t) =
          !forbidden bl bs o := by
        cases o <;>
          simp only [atomTokens, ordTokens, List.cons_append, List.all_cons, List.all_append,
            all_termTokens, all_numTokens, Bool.and_true] <;> rfl
      simp only [tokens, key, Formula.atoms, Set.mem_singleton_iff, Bool.not_eq_true']
      constructor
      · rintro h o' _ _ he
        cases he
        exact h
      · intro h
        exact h o s t rfl
    | rel P ts =>
      simp only [tokens, atomTokens, List.all_cons, List.all_append, all_numTokens,
        all_flatMap_termTokens, List.all_nil]
      simp [Formula.atoms, kindToken]
  | neg φ ih =>
    simp only [tokens, List.all_cons, Formula.atoms, Bool.and_eq_true, ih]
    simp [kindToken]
  | and φ ψ ih₁ ih₂ =>
    simp only [tokens, Formula.atoms, List.all_cons, List.all_append, Bool.and_eq_true,
      Set.mem_union, ih₁, ih₂]
    constructor
    · rintro ⟨-, h₁, h₂⟩ o s t (h | h)
      · exact h₁ o s t h
      · exact h₂ o s t h
    · intro h
      exact ⟨rfl, fun o s t ho => h o s t (Or.inl ho), fun o s t ho => h o s t (Or.inr ho)⟩
  | or φ ψ ih₁ ih₂ =>
    simp only [tokens, Formula.atoms, List.all_cons, List.all_append, Bool.and_eq_true,
      Set.mem_union, ih₁, ih₂]
    constructor
    · rintro ⟨-, h₁, h₂⟩ o s t (h | h)
      · exact h₁ o s t h
      · exact h₂ o s t h
    · intro h
      exact ⟨rfl, fun o s t ho => h o s t (Or.inl ho), fun o s t ho => h o s t (Or.inr ho)⟩
  | ex v φ ih =>
    simp only [tokens, List.all_cons, Formula.atoms, Bool.and_eq_true, ih, hv]
    simp [kindToken]
  | all v φ ih =>
    simp only [tokens, List.all_cons, Formula.atoms, Bool.and_eq_true, ih, hv]
    simp [kindToken]
  | exGe n v φ ih =>
    simp only [tokens, List.all_cons, List.all_append, Formula.atoms, Bool.and_eq_true, ih, hv,
      all_numTokens]
    simp [kindToken]

/-- No token of a formula is of a forbidden kind exactly if none of its distinguished symbols
is. -/
theorem all_tokens_kindTest_iff (bl bs : Bool) (φ : Formula ℕ ℕ) :
    (tokens φ).all (fun t => !kindToken bl bs t) = true ↔
      ∀ o ∈ φ.ordSyms, forbidden bl bs o = false := by
  rw [all_tokens_iff_atoms]
  exact ⟨fun h o ⟨s, t, ho⟩ => h o s t ho, fun h o s t ho => h o ⟨s, t, ho⟩⟩

/-- On the code of a formula, the test on the kinds accepts exactly if no distinguished symbol
of the formula is of a forbidden kind. -/
theorem kindTest_code_iff (bl bs : Bool) (φ : Formula ℕ ℕ) :
    kindTest bl bs (code φ) = [true] ↔ ∀ o ∈ φ.ordSyms, forbidden bl bs o = false := by
  rw [kindTest, Lax238815Proofs.StepsOnTokens.dec_code, List.cons.injEq, and_iff_left rfl]
  exact all_tokens_kindTest_iff bl bs φ

/-! ### The test for unary auxiliary symbols -/

/-- The options of the stack machine for sentences without counting quantifiers or constants,
all of whose predicates are unary. -/
def optUnary : Opts := ⟨false, false, false, false⟩

/-- The test whether a word is the code of a sentence without counting quantifiers or
constants, all of whose predicates are unary: it splits into tokens that write it back, and the
stack machine with these options accepts the tokens. -/
def unaryTest (w : Word) : Word :=
  [[decide ((Lax238815Proofs.StepsOnTokens.dec w).flatMap Token.bits = w),
    decide ((Lax238815Proofs.StepsOnTokens.dec w).foldl
      (fun acc a => Lax238815Proofs.CodeRecogniser.stkStep optUnary a acc)
      [some (Obl.form (false, false))] = [])].all id]

/-- The test for unary auxiliary symbols is computable in polynomial time. -/
theorem polyTime_unaryTest : PolyTime unaryTest := by
  exact Lax238815Proofs.PolyTimeBasics.polyTime_comp
    (Lax238815Proofs.PolyTimeClosure.polyTime_append
      (Lax238815Proofs.PolyTimeIteration.polyTime_decide_eq
        (Lax238815Proofs.PolyTimeBasics.polyTime_comp Lax238815Proofs.StepsOnTokens.pt_dec
          (Lax238815Proofs.PolyTimeClosure.polyTime_flatMap Token.bits))
        Lax238815Proofs.PolyTimeBasics.polyTime_id)
      (Lax238815Proofs.CodeRecogniser.polyTime_stk optUnary (false, false)))
    (Lax238815Proofs.PolyTimeIteration.polyTime_all id)

/-- On the code of a formula, the test for unary auxiliary symbols accepts exactly if the
formula is a sentence without counting quantifiers or constants, all of whose predicates are
unary. -/
theorem unaryTest_code_iff (φ : Formula ℕ ℕ) :
    unaryTest (code φ) = [true] ↔ φ.IsSentence ∧ φ.CountingFree ∧ φ.UnaryAuxiliary := by
  have hgood : (tokens φ).foldl (fun acc a => Lax238815Proofs.CodeRecogniser.stkStep optUnary a acc)
      [some (Obl.form (false, false))] = [] ↔ Good optUnary (false, false) φ := by
    rw [Lax238815Proofs.CodeRecogniser.foldl_stkStep_eq_nil_iff]
    constructor
    · rintro ⟨ψ, hψ, he⟩
      rwa [tokens_injective he]
    · exact fun h => ⟨φ, h, rfl⟩
  have hback : (tokens φ).flatMap Token.bits = code φ := rfl
  simp only [unaryTest, Lax238815Proofs.StepsOnTokens.dec_code, hback, hgood, List.all_cons,
    List.all_nil, id, decide_true, Bool.true_and, Bool.and_true, List.cons.injEq, and_true,
    decide_eq_true_eq]
  rw [optUnary, good_unaryAuxiliary_iff]
  simp

/-! ### The reductions -/

/-- For `O ⊆ O'` such that a symbol of `O'` is in `O` exactly if its kind is not forbidden, the
finite satisfiability problem for `FO²[O]` reduces to the one for `FO²[O']`: the codes of the
sentences without symbols of a forbidden kind are kept. -/
theorem reduces_finSat_of_subset {O O' : Set OrdSym} (bl bs : Bool) (hO : O ⊆ O')
    (hK : ∀ o ∈ O', o ∈ O ↔ forbidden bl bs o = false) :
    Reduces (finSatProblem O) (finSatProblem O') := by
  refine reduces_of_test (polyTime_kindTest bl bs) (noInstance_not_mem_finSat O')
    (fun φ hφ => (kindTest_code_iff bl bs φ).2 fun o ho =>
      (hK o (hO (hφ.1.1.2 ho))).1 (hφ.1.1.2 ho)) fun φ hc => ?_
  have hc' := (kindTest_code_iff bl bs φ).1 hc
  constructor
  · rintro ⟨hφ, hsat⟩
    exact ⟨fo2_mono hO hφ, (finSat_iff_of_subset hO hφ.1.2).1 hsat⟩
  · rintro ⟨hφ, hsat⟩
    have hsub : φ.ordSyms ⊆ O := fun o ho => (hK o (hφ.1.2 ho)).2 (hc' o ho)
    exact ⟨⟨⟨hφ.1.1, hsub⟩, hφ.2⟩, (finSat_iff_of_subset hO hsub).2 hsat⟩

/-- For `O ⊆ O'` such that a symbol of `O'` is in `O` exactly if its kind is not forbidden, the
finite satisfiability problem for `FO²[O]` over signatures without auxiliary non-unary
predicates or constant symbols reduces to the one for `FO²[O']` over such signatures. -/
theorem reduces_unaryFinSat_of_subset {O O' : Set OrdSym} (bl bs : Bool) (hO : O ⊆ O')
    (hK : ∀ o ∈ O', o ∈ O ↔ forbidden bl bs o = false) :
    Reduces (unaryFinSatProblem O) (unaryFinSatProblem O') := by
  refine reduces_of_test (polyTime_kindTest bl bs) (noInstance_not_mem_unaryFinSat O')
    (fun φ hφ => (kindTest_code_iff bl bs φ).2 fun o ho =>
      (hK o (hO (hφ.1.1.2 ho))).1 (hφ.1.1.2 ho)) fun φ hc => ?_
  have hc' := (kindTest_code_iff bl bs φ).1 hc
  constructor
  · rintro ⟨hφ, hu, hsat⟩
    exact ⟨fo2_mono hO hφ, hu, (finSat_iff_of_subset hO hφ.1.2).1 hsat⟩
  · rintro ⟨hφ, hu, hsat⟩
    have hsub : φ.ordSyms ⊆ O := fun o ho => (hK o (hφ.1.2 ho)).2 (hc' o ho)
    exact ⟨⟨⟨hφ.1.1, hsub⟩, hφ.2⟩, hu, (finSat_iff_of_subset hO hsub).2 hsat⟩

/-- The finite satisfiability problem for `FO²[O]` over signatures without auxiliary non-unary
predicates or constant symbols reduces to the unrestricted one: the codes of the sentences
whose auxiliary symbols are unary predicates are kept. -/
theorem reduces_unaryFinSat_finSat (O : Set OrdSym) :
    Reduces (unaryFinSatProblem O) (finSatProblem O) := by
  refine reduces_of_test polyTime_unaryTest (noInstance_not_mem_finSat O)
    (fun φ hφ => (unaryTest_code_iff φ).2 ⟨hφ.1.1.1, hφ.1.2, hφ.2.1⟩) fun φ hc => ?_
  have hu := ((unaryTest_code_iff φ).1 hc).2.2
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hu, h.2⟩⟩

end Lax238815Proofs.SymbolFilters
