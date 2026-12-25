import Lax238815.ExpspaceMembership
import Lax238815.Scott
import Lax238815.LineBound
import Lax238815.SatImpliesLines
import Lax238815.LinesImplySat
import Lax238815.NondeterministicSpace
import Lax238815Proofs.CodeFacts
import Lax238815Proofs.SpaceBridge
import Lax238815Proofs.NexptimeClosure
import Lax238815Proofs.PolyTimeIteration.Loops
import Lax238815Proofs.TokenReading
import Lax238815Proofs.CodeRecogniser
import Lax238815Proofs.StepsOnTokens
import Lax238815Proofs.FormulaFacts
import Mathlib.Tactic

set_option linter.unusedVariables.analyzeTactics true

/-!
# Two linear orders and one successor in exponential space

The finite satisfiability problem for `FO²[{⪯₁, S₁, ⪯₂}]` is in `ExpSpace`. The paper swaps
the two orders and gives a nondeterministic algorithm for `FO²[{⪯₁, ⪯₂, S₂}]`: it guesses a
run of the reduction to Scott normal form and then, one after another, the processing lines of
a sequence, each with exponentially many elements, checking the conditions on a line and the
gluing rules for the last two lines and keeping only the last line. By the two lemmas on
sequences of lines, some run accepts exactly if the sentence has a finite model. All runs halt
in exponential space, and Savitch's theorem turns the algorithm into a deterministic one.
-/

namespace Lax238815Proofs

open Lax434930.PolynomialTime Lax434930.Certificates
open Lax238815.Syntax Lax238815.OrderedStructures Lax238815.ScottNormalForm
open Lax238815.SentenceCodes Lax238815.PolynomialTime Lax238815.DecisionProblems
open Lax238815.ProcessingLine Lax238815.GluingRules Lax238815.LineBound

/-- The word `y` is a run of the procedure `T` on the word `v`, which is the code of the
`FO²[{⪯₁, ⪯₂, S₂}]`-sentence `φ`, and the output of the run is the code of the sentence in
Scott normal form with universal conjunct `χ` and existential conjuncts `χs`. -/
def ExpspaceMembership.NormalFormRun (T : Procedure) (v : Word) (φ : Formula ℕ ℕ) (y : Word)
    {m : ℕ} (χ : Formula ℕ ℕ) (χs : Fin m → Formula ℕ ℕ) : Prop :=
  φ ∈ (FO2 O : Set (Formula ℕ ℕ)) ∧ code φ = v ∧ T.IsRun v y ∧
    T.output v y = code (scott χ χs) ∧ IsNormalForm O χ χs

/-- Every line of the sequence `ls` has at most `L` elements, named in `{1, …, 2L}`, where `L`
is the bound of the sentence with conjuncts `χ` and `χs`. -/
def ExpspaceMembership.Small {m : ℕ} (χ : Formula ℕ ℕ) (χs : Fin m → Formula ℕ ℕ)
    (ls : List (Line ℕ ℕ ℕ)) : Prop :=
  ∀ ℓ ∈ ls, ℓ.dom.ncard ≤ boundL χ χs ∧ ∀ n ∈ ℓ.dom, 1 ≤ n ∧ n ≤ 2 * boundL χ χs

/-- An accepting run on the input `v` of the algorithm with start test `I`, step test `S` and
final test `F`: a non-empty sequence `cs` of words, the successive contents of the memory of
the algorithm, such that the first word passes the start test, every two consecutive words
pass the step test, and the last word passes the final test. Every test also reads the input:
the start and the final test are applied to the pair of `v` and a word, and the step test to
the pair of `v` and the pair of two consecutive words.

The algorithm of the paper also rejects after `2^s` lines. This notion has no such cutoff: an
accepting run may have any length. The count is added by the machine in the proof of
`ExpspaceMembership.step7`, where a shortest accepting run repeats no word. -/
def ExpspaceMembership.Accepts (I S F : Word → Bool) (v : Word) (cs : List Word) : Prop :=
  ∃ h : cs ≠ [], I (pair v (cs.head h)) = true ∧
    cs.IsChain (fun c d => S (pair v (pair c d)) = true) ∧ F (pair v (cs.getLast h)) = true

/-- A block of five bits. -/
abbrev ExpspaceMembership.Blk := List.Vector Bool 5

/-- A token as a block of five bits. -/
def ExpspaceMembership.tv (t : Token) : ExpspaceMembership.Blk := ⟨t.bits, rfl⟩

/-- Different tokens are different blocks. -/
theorem ExpspaceMembership.tv_injective : Function.Injective ExpspaceMembership.tv :=
  fun _ _ h => CodeFacts.bits_injective (congrArg Subtype.val h)

/-- The block of `⪯`. -/
abbrev ExpspaceMembership.bL : ExpspaceMembership.Blk := ExpspaceMembership.tv Token.le
/-- The block of `S`. -/
abbrev ExpspaceMembership.bS : ExpspaceMembership.Blk := ExpspaceMembership.tv Token.succ
/-- The block of the digit `1`. -/
abbrev ExpspaceMembership.bO : ExpspaceMembership.Blk := ExpspaceMembership.tv Token.one
/-- The block of the digit `0`. -/
abbrev ExpspaceMembership.bZ : ExpspaceMembership.Blk := ExpspaceMembership.tv Token.zero
/-- The block of the stop token. -/
abbrev ExpspaceMembership.bT : ExpspaceMembership.Blk := ExpspaceMembership.tv Token.stop

open ExpspaceMembership in
/-- The exchange of the indices `1` and `2` on blocks: after the block of `⪯` or of `S`, the
blocks of the number `1` become those of `2`, and conversely; all other blocks are kept. -/
def ExpspaceMembership.sw : List Blk → List Blk
  | [] => []
  | a :: r =>
    if a = bL ∨ a = bS then
      if r.take 2 = [bO, bT] then a :: bZ :: bO :: bT :: ExpspaceMembership.sw (r.drop 2)
      else if r.take 3 = [bZ, bO, bT] then a :: bO :: bT :: ExpspaceMembership.sw (r.drop 3)
      else a :: ExpspaceMembership.sw r
    else a :: ExpspaceMembership.sw r
termination_by l => l.length
decreasing_by all_goals simp; try omega

namespace ExpspaceMembership

/-- `sw` maps the empty list of blocks to the empty list. -/
theorem sw_nil : sw [] = [] := by rw [sw]

/-- A first block other than those of `⪯` and `S` is copied, and `sw` goes on with the rest. -/
theorem sw_cons_of_not {a : Blk} (h : ¬ (a = bL ∨ a = bS)) (r : List Blk) :
    sw (a :: r) = a :: sw r := by
  rw [sw, if_neg h]

/-- After the block of `⪯` or of `S`, `sw` turns the blocks of the number `1` into those of `2`. -/
theorem sw_one {a : Blk} (h : a = bL ∨ a = bS) (r : List Blk) :
    sw (a :: bO :: bT :: r) = a :: bZ :: bO :: bT :: sw r := by
  rw [sw, if_pos h, if_pos (by simp)]
  simp

/-- After the block of `⪯` or of `S`, `sw` turns the blocks of the number `2` into those of `1`. -/
theorem sw_two {a : Blk} (h : a = bL ∨ a = bS) (r : List Blk) :
    sw (a :: bZ :: bO :: bT :: r) = a :: bO :: bT :: sw r := by
  rw [sw, if_pos h, if_neg (by simp; decide), if_pos (by simp)]
  simp

/-- A block of `⪯` or `S` not followed by the blocks of `1` or `2` is copied by `sw`. -/
theorem sw_keep {a : Blk} (h : a = bL ∨ a = bS) (r : List Blk) (h2 : r.take 2 ≠ [bO, bT])
    (h3 : r.take 3 ≠ [bZ, bO, bT]) : sw (a :: r) = a :: sw r := by
  rw [sw, if_pos h, if_neg h2, if_neg h3]

/-- `sw` keeps the first block of a non-empty list of blocks. -/
theorem sw_head (a : Blk) (r : List Blk) : ∃ r', sw (a :: r) = a :: r' := by
  rw [sw]
  split_ifs <;> exact ⟨_, rfl⟩

/-- The block of a token other than `⪯` and `S` is neither the block of `⪯` nor that of `S`. -/
theorem not_head_of_tv {t : Token} (h1 : t ≠ Token.le) (h2 : t ≠ Token.succ) :
    ¬ (tv t = bL ∨ tv t = bS) := by
  rintro (h | h)
  · exact h1 (tv_injective h)
  · exact h2 (tv_injective h)

/-- If no block of `p` is that of `⪯` or `S`, then `sw r` begins with `p` exactly if `r` does. -/
theorem take_sw (p : List Blk) (hp : ∀ c ∈ p, ¬ (c = bL ∨ c = bS)) (r : List Blk) :
    (sw r).take p.length = p ↔ r.take p.length = p := by
  induction p generalizing r with
  | nil => simp
  | cons c p ih =>
    cases r with
    | nil => simp [sw_nil]
    | cons b r =>
      by_cases hb : b = bL ∨ b = bS
      · obtain ⟨r', hr'⟩ := sw_head b r
        have hcb : c ≠ b := fun h => hp c (by simp) (h ▸ hb)
        rw [hr']
        simp only [List.length_cons, List.take_succ_cons, List.cons.injEq]
        constructor
        · rintro ⟨h, -⟩; exact absurd h.symm hcb
        · rintro ⟨h, -⟩; exact absurd h.symm hcb
      · rw [sw_cons_of_not hb]
        simp only [List.length_cons, List.take_succ_cons, List.cons.injEq]
        rw [ih (fun d hd => hp d (by simp [hd]))]

/-- `sw` is an involution: applied twice, it gives back the list of blocks. -/
theorem sw_sw (w : List Blk) : sw (sw w) = w := by
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | _ n ih =>
    match w with
    | [] => simp [sw_nil]
    | a :: r =>
      by_cases ha : a = bL ∨ a = bS
      · by_cases h2 : r.take 2 = [bO, bT]
        · have hr : r = bO :: bT :: r.drop 2 := by
            conv_lhs => rw [← List.take_append_drop 2 r, h2]
            rfl
          rw [hr, sw_one ha, sw_two ha, ih (r.drop 2).length (by simp at hn ⊢; omega) _ rfl]
        · by_cases h3 : r.take 3 = [bZ, bO, bT]
          · have hr : r = bZ :: bO :: bT :: r.drop 3 := by
              conv_lhs => rw [← List.take_append_drop 3 r, h3]
              rfl
            rw [hr, sw_two ha, sw_one ha,
              ih (r.drop 3).length (by simp at hn ⊢; omega) _ rfl]
          · have hn' : ∀ c ∈ [bO, bT], ¬ (c = bL ∨ c = bS) := by decide
            have hz' : ∀ c ∈ [bZ, bO, bT], ¬ (c = bL ∨ c = bS) := by decide
            have e2 := take_sw _ hn' r
            have e3 := take_sw _ hz' r
            simp only [List.length_cons, List.length_nil, Nat.reduceAdd] at e2 e3
            rw [sw_keep ha r h2 h3, sw_keep ha _ (fun h => h2 (e2.mp h)) (fun h => h3 (e3.mp h)),
              ih r.length (by simp at hn ⊢; omega) _ rfl]
      · rw [sw_cons_of_not ha, sw_cons_of_not ha, ih r.length (by simp at hn ⊢; omega) _ rfl]

/-- The states of the transducer that computes `sw`: the blocks read after the block of `⪯`
(`true`) or of `S` (`false`) that may still begin the blocks of `1` or `2`. -/
inductive St
  /-- The empty state: no block is kept. -/
  | e
  /-- The block of `⪯` (`i = true`) or of `S` (`i = false`) is kept. -/
  | h (i : Bool)
  /-- The block of `⪯` or of `S` and the block of the digit `1` are kept. -/
  | ho (i : Bool)
  /-- The block of `⪯` or of `S` and the block of the digit `0` are kept. -/
  | hz (i : Bool)
  /-- The block of `⪯` or of `S` and the blocks of the digits `0` and `1` are kept. -/
  | hzo (i : Bool)
  deriving DecidableEq, Fintype

/-- The block of `⪯` or of `S`. -/
def hd (i : Bool) : Blk := if i then bL else bS

/-- `hd i` is the block of `⪯` or that of `S`. -/
theorem hd_head (i : Bool) : hd i = bL ∨ hd i = bS := by
  cases i <;> simp [hd]

/-- The state after a block read in the empty state. -/
def step0 (x : Blk) : St := if x = bL then .h true else if x = bS then .h false else .e

/-- The blocks written on a block read in the empty state. -/
def out0 (x : Blk) : List Blk := if x = bL ∨ x = bS then [] else [x]

/-- The transition function. -/
def stp : St → Blk → St
  | .e, x => step0 x
  | .h i, x => if x = bO then .ho i else if x = bZ then .hz i else step0 x
  | .ho _, x => if x = bT then .e else step0 x
  | .hz i, x => if x = bO then .hzo i else step0 x
  | .hzo _, x => if x = bT then .e else step0 x

/-- The output function. -/
def wr : St → Blk → List Blk
  | .e, x => out0 x
  | .h i, x => if x = bO ∨ x = bZ then [] else hd i :: out0 x
  | .ho i, x => if x = bT then [hd i, bZ, bO, bT] else [hd i, bO] ++ out0 x
  | .hz i, x => if x = bO then [] else [hd i, bZ] ++ out0 x
  | .hzo i, x => if x = bT then [hd i, bO, bT] else [hd i, bZ, bO] ++ out0 x

/-- The blocks kept in a state. -/
def fin : St → List Blk
  | .e => []
  | .h i => [hd i]
  | .ho i => [hd i, bO]
  | .hz i => [hd i, bZ]
  | .hzo i => [hd i, bZ, bO]

/-- The blocks of the digits `0` and `1` differ. -/
theorem bZ_ne_bO : bZ ≠ bO := by decide
/-- The blocks of the digits `1` and `0` differ. -/
theorem bO_ne_bZ : bO ≠ bZ := by decide

/-- The output on `x` in the empty state, then `sw` of the kept blocks and `w`, is `sw (x :: w)`. -/
theorem out0_sw (x : Blk) (w : List Blk) :
    out0 x ++ sw (fin (step0 x) ++ w) = sw (x :: w) := by
  by_cases hL : x = bL
  · subst hL
    rw [out0, if_pos (Or.inl rfl), step0, if_pos rfl]
    rfl
  · by_cases hS : x = bS
    · subst hS
      rw [out0, if_pos (Or.inr rfl), step0, if_neg hL, if_pos rfl]
      rfl
    · have hn : ¬ (x = bL ∨ x = bS) := by tauto
      rw [out0, if_neg hn, step0, if_neg hL, if_neg hS, sw_cons_of_not hn]
      rfl

/-- Started in the state `q`, the transducer writes on `w` the list `sw` of `fin q ++ w`. -/
theorem transduce_eq (w : List Blk) (q : St) :
    PolyTimeClosure.transduce stp wr fin q w = sw (fin q ++ w) := by
  induction w generalizing q with
  | nil =>
    rw [PolyTimeClosure.transduce_nil, List.append_nil]
    cases q with
    | e => exact sw_nil.symm
    | h i =>
      change [hd i] = sw [hd i]
      rw [sw_keep (hd_head i) [] (by simp) (by simp), sw_nil]
    | ho i =>
      change [hd i, bO] = sw [hd i, bO]
      rw [sw_keep (hd_head i) _ (by simp) (by simp), sw_cons_of_not (by decide), sw_nil]
    | hz i =>
      change [hd i, bZ] = sw [hd i, bZ]
      rw [sw_keep (hd_head i) _ (by simp [bZ_ne_bO]) (by simp), sw_cons_of_not (by decide),
        sw_nil]
    | hzo i =>
      change [hd i, bZ, bO] = sw [hd i, bZ, bO]
      rw [sw_keep (hd_head i) _ (by simp [bZ_ne_bO]) (by simp), sw_cons_of_not (by decide),
        sw_cons_of_not (by decide), sw_nil]
  | cons x w ih =>
    rw [PolyTimeClosure.transduce_cons, ih]
    cases q with
    | e => exact out0_sw x w
    | h i =>
      by_cases hO : x = bO
      · subst hO
        change [] ++ sw ([hd i, bO] ++ w) = sw ([hd i] ++ bO :: w)
        rfl
      · by_cases hZ : x = bZ
        · subst hZ
          change wr (St.h i) bZ ++ sw (fin (if bZ = bO then St.ho i else St.hz i) ++ w) = _
          rw [if_neg bZ_ne_bO]
          change [] ++ sw ([hd i, bZ] ++ w) = sw ([hd i] ++ bZ :: w)
          rfl
        · change (if x = bO ∨ x = bZ then [] else hd i :: out0 x) ++
            sw (fin (if x = bO then St.ho i else if x = bZ then St.hz i else step0 x) ++ w) =
            sw (hd i :: x :: w)
          rw [if_neg (not_or.mpr ⟨hO, hZ⟩), if_neg hO, if_neg hZ, List.cons_append, out0_sw,
            sw_keep (hd_head i) _ (by simp [hO]) (by simp [hZ])]
    | ho i =>
      by_cases hT : x = bT
      · subst hT
        change (if bT = bT then [hd i, bZ, bO, bT] else [hd i, bO] ++ out0 bT) ++
          sw (fin (if bT = bT then St.e else step0 bT) ++ w) = sw (hd i :: bO :: bT :: w)
        rw [if_pos rfl, if_pos rfl, sw_one (hd_head i)]
        rfl
      · change (if x = bT then [hd i, bZ, bO, bT] else [hd i, bO] ++ out0 x) ++
          sw (fin (if x = bT then St.e else step0 x) ++ w) = sw (hd i :: bO :: x :: w)
        rw [if_neg hT, if_neg hT, List.append_assoc, out0_sw,
          sw_keep (hd_head i) _ (by simp [hT]) (by simp [bO_ne_bZ]),
          sw_cons_of_not (a := bO) (by decide)]
        rfl
    | hz i =>
      by_cases hO : x = bO
      · subst hO
        change (if bO = bO then [] else [hd i, bZ] ++ out0 bO) ++
          sw (fin (if bO = bO then St.hzo i else step0 bO) ++ w) = sw (hd i :: bZ :: bO :: w)
        rw [if_pos rfl, if_pos rfl]
        rfl
      · change (if x = bO then [] else [hd i, bZ] ++ out0 x) ++
          sw (fin (if x = bO then St.hzo i else step0 x) ++ w) = sw (hd i :: bZ :: x :: w)
        rw [if_neg hO, if_neg hO, List.append_assoc, out0_sw,
          sw_keep (hd_head i) _ (by simp [bZ_ne_bO]) (by simp [hO]),
          sw_cons_of_not (a := bZ) (by decide)]
        rfl
    | hzo i =>
      by_cases hT : x = bT
      · subst hT
        change (if bT = bT then [hd i, bO, bT] else [hd i, bZ, bO] ++ out0 bT) ++
          sw (fin (if bT = bT then St.e else step0 bT) ++ w) =
            sw (hd i :: bZ :: bO :: bT :: w)
        rw [if_pos rfl, if_pos rfl, sw_two (hd_head i)]
        rfl
      · change (if x = bT then [hd i, bO, bT] else [hd i, bZ, bO] ++ out0 x) ++
          sw (fin (if x = bT then St.e else step0 x) ++ w) = sw (hd i :: bZ :: bO :: x :: w)
        rw [if_neg hT, if_neg hT, List.append_assoc, out0_sw,
          sw_keep (hd_head i) _ (by simp [bZ_ne_bO]) (by simp [hT]),
          sw_cons_of_not (a := bZ) (by decide), sw_cons_of_not (a := bO) (by decide)]
        rfl

/-- `sw` is computable in polynomial time. -/
theorem polyTime_sw : PolyTime sw :=
  PolyTimeBasics.polyTime_of_eq (PolyTimeClosure.polyTime_transduce stp wr fin St.e)
    fun w => transduce_eq w St.e

/-- Blocks of tokens other than `⪯` and `S` are copied. -/
theorem sw_noOrd (l : List Token) (hl : ∀ t ∈ l, t ≠ Token.le ∧ t ≠ Token.succ)
    (r : List Blk) : sw (l.map tv ++ r) = l.map tv ++ sw r := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    have ht := hl t (by simp)
    rw [List.map_cons, List.cons_append, sw_cons_of_not (not_head_of_tv ht.1 ht.2),
      ih fun u hu => hl u (by simp [hu])]
    rfl

/-- No token of a number is `⪯` or `S`. -/
theorem noOrd_numTokens (n : ℕ) : ∀ t ∈ numTokens n, t ≠ Token.le ∧ t ≠ Token.succ := by
  intro t ht
  simp only [numTokens, List.mem_append, List.mem_map, List.mem_singleton] at ht
  rcases ht with ⟨b, _, rfl⟩ | rfl
  · cases b <;> simp
  · simp

/-- No token of a term is `⪯` or `S`. -/
theorem noOrd_termTokens (u : Term ℕ) :
    ∀ t ∈ termTokens u, t ≠ Token.le ∧ t ≠ Token.succ := by
  intro t ht
  cases u with
  | var v => cases v <;> simp_all [termTokens, varToken]
  | const c =>
    simp only [termTokens, List.mem_cons] at ht
    rcases ht with rfl | ht
    · simp
    · exact noOrd_numTokens c t ht

/-- The token of a variable is neither `⪯` nor `S`. -/
theorem noOrd_varToken (v : Var) : varToken v ≠ Token.le ∧ varToken v ≠ Token.succ := by
  cases v <;> simp [varToken]

/-- The blocks of a number at the front of a word whose first blocks are those of a number
`j` are those of `j`. -/
theorem num_take (i j : ℕ) (r : List Blk)
    (h : ((numTokens i).map tv ++ r).take (numTokens j).length = (numTokens j).map tv) :
    i = j := by
  have hinj : Function.Injective (List.map tv) := List.map_injective_iff.mpr tv_injective
  by_cases hle : (numTokens j).length ≤ (numTokens i).length
  · rw [List.take_append_of_le_length (by simpa using hle), ← List.map_take] at h
    have h' := hinj h
    have := CodeFacts.numTokens_append_inj (n := i) (m := j) (r := [])
      (r' := (numTokens i).drop (numTokens j).length)
      (by rw [List.append_nil]; conv_lhs => rw [← List.take_append_drop
        (numTokens j).length (numTokens i), h'])
    exact this.1
  · have h2 := congrArg (List.take (numTokens i).length) h
    rw [List.take_take, min_eq_left (by omega), List.take_append_of_le_length (by simp),
      List.take_of_length_le (by simp), ← List.map_take] at h2
    have h' := hinj h2
    have := CodeFacts.numTokens_append_inj (n := j) (m := i) (r := [])
      (r' := (numTokens j).drop (numTokens i).length)
      (by rw [List.append_nil]; conv_lhs => rw [← List.take_append_drop
        (numTokens i).length (numTokens j), ← h'])
    exact this.1.symm

/-- The exchange of the indices `1` and `2`. -/
def renIdx (i : ℕ) : ℕ := if i = 1 then 2 else if i = 2 then 1 else i

/-- The exchange of the indices `1` and `2` of a distinguished symbol. -/
def renSym : OrdSym → OrdSym
  | .le i => .le (renIdx i)
  | .succ i => .succ (renIdx i)

/-- Exchanging the indices `1` and `2` twice gives back the index. -/
theorem renIdx_renIdx (i : ℕ) : renIdx (renIdx i) = i := by
  unfold renIdx; split_ifs <;> omega

/-- Exchanging the indices `1` and `2` twice gives back the distinguished symbol. -/
theorem renSym_renSym (o : OrdSym) : renSym (renSym o) = o := by
  cases o <;> simp [renSym, renIdx_renIdx]

/-- On the blocks of `⪯` or `S` with index `i`, `sw` writes those with index `renIdx i`. -/
theorem sw_ord_head (t : Token) (ht : t = Token.le ∨ t = Token.succ) (i : ℕ) (r : List Blk) :
    sw (((t :: numTokens i).map tv) ++ r) = (t :: numTokens (renIdx i)).map tv ++ sw r := by
  have hh : tv t = bL ∨ tv t = bS := by rcases ht with rfl | rfl <;> simp
  by_cases h1 : i = 1
  · subst h1
    rw [show renIdx 1 = 2 from rfl, CodeFacts.numTokens_one, CodeFacts.numTokens_two]
    exact sw_one hh r
  · by_cases h2 : i = 2
    · subst h2
      rw [show renIdx 2 = 1 from rfl, CodeFacts.numTokens_one, CodeFacts.numTokens_two]
      exact sw_two hh r
    · have hr : renIdx i = i := by unfold renIdx; rw [if_neg h1, if_neg h2]
      rw [hr, List.map_cons, List.cons_append, sw_keep hh _ ?_ ?_,
        sw_noOrd _ (noOrd_numTokens i)]
      · rfl
      · intro h
        apply h1
        apply num_take i 1 r
        rw [CodeFacts.numTokens_one]
        simpa using h
      · intro h
        apply h2
        apply num_take i 2 r
        rw [CodeFacts.numTokens_two]
        simpa using h

end ExpspaceMembership

/-- The formula with the indices `1` and `2` of its distinguished symbols exchanged. -/
def ExpspaceMembership.renF {ν κ : Type} : Formula ν κ → Formula ν κ
  | .verum => .verum
  | .atom (.eq s t) => .atom (.eq s t)
  | .atom (.ord o s t) => .atom (.ord (ExpspaceMembership.renSym o) s t)
  | .atom (.rel P ts) => .atom (.rel P ts)
  | .neg φ => .neg (ExpspaceMembership.renF φ)
  | .and φ ψ => .and (ExpspaceMembership.renF φ) (ExpspaceMembership.renF ψ)
  | .or φ ψ => .or (ExpspaceMembership.renF φ) (ExpspaceMembership.renF ψ)
  | .ex v φ => .ex v (ExpspaceMembership.renF φ)
  | .all v φ => .all v (ExpspaceMembership.renF φ)
  | .exGe n v φ => .exGe n v (ExpspaceMembership.renF φ)

namespace ExpspaceMembership

/-- On the blocks of `φ` followed by `r`, `sw` writes the blocks of `renF φ`, then `sw r`. -/
theorem sw_tokens (φ : Formula ℕ ℕ) (r : List Blk) :
    sw ((tokens φ).map tv ++ r) = (tokens (renF φ)).map tv ++ sw r := by
  induction φ generalizing r with
  | verum => exact sw_noOrd [Token.verum] (by simp) r
  | atom a =>
    cases a with
    | eq s t =>
      refine sw_noOrd _ ?_ r
      intro u hu
      simp only [tokens, atomTokens, List.mem_cons, List.mem_append] at hu
      rcases hu with rfl | hu | hu
      · simp
      · exact noOrd_termTokens s u hu
      · exact noOrd_termTokens t u hu
    | ord o s t =>
      have hst : ∀ u ∈ termTokens s ++ termTokens t, u ≠ Token.le ∧ u ≠ Token.succ := by
        intro u hu
        rcases List.mem_append.mp hu with hu | hu
        · exact noOrd_termTokens s u hu
        · exact noOrd_termTokens t u hu
      cases o with
      | le i =>
        change sw ((Token.le :: numTokens i ++ (termTokens s ++ termTokens t)).map tv ++ r) =
          (Token.le :: numTokens (renIdx i) ++ (termTokens s ++ termTokens t)).map tv ++ sw r
        rw [List.map_append, List.append_assoc, sw_ord_head _ (Or.inl rfl),
          sw_noOrd _ hst]
        simp only [List.map_append, List.append_assoc]
      | succ i =>
        change sw ((Token.succ :: numTokens i ++ (termTokens s ++ termTokens t)).map tv ++ r) =
          (Token.succ :: numTokens (renIdx i) ++ (termTokens s ++ termTokens t)).map tv ++ sw r
        rw [List.map_append, List.append_assoc, sw_ord_head _ (Or.inr rfl),
          sw_noOrd _ hst]
        simp only [List.map_append, List.append_assoc]
    | rel P ts =>
      refine sw_noOrd _ ?_ r
      intro u hu
      simp only [tokens, atomTokens, List.mem_cons, List.mem_append, List.mem_flatMap] at hu
      rcases hu with rfl | hu | ⟨w, _, hu⟩ | hu
      · simp
      · exact noOrd_numTokens P u hu
      · exact noOrd_termTokens w u hu
      · rcases hu with rfl | hu
        · simp
        · simp at hu
  | neg φ ih =>
    change sw (tv Token.neg :: ((tokens φ).map tv ++ r)) = tv Token.neg :: _
    rw [sw_cons_of_not (not_head_of_tv (by simp) (by simp)), ih]
    rfl
  | and φ ψ ihφ ihψ =>
    change sw (tv Token.and :: ((tokens φ ++ tokens ψ).map tv ++ r)) = tv Token.and :: _
    rw [sw_cons_of_not (not_head_of_tv (by simp) (by simp)), List.map_append,
      List.append_assoc, ihφ, ihψ]
    simp
  | or φ ψ ihφ ihψ =>
    change sw (tv Token.or :: ((tokens φ ++ tokens ψ).map tv ++ r)) = tv Token.or :: _
    rw [sw_cons_of_not (not_head_of_tv (by simp) (by simp)), List.map_append,
      List.append_assoc, ihφ, ihψ]
    simp
  | ex v φ ih =>
    change sw ([Token.ex, varToken v].map tv ++ ((tokens φ).map tv ++ r)) = _
    rw [sw_noOrd _ (by simp [noOrd_varToken]), ih]
    rfl
  | all v φ ih =>
    change sw ([Token.all, varToken v].map tv ++ ((tokens φ).map tv ++ r)) = _
    rw [sw_noOrd _ (by simp [noOrd_varToken]), ih]
    rfl
  | exGe n v φ ih =>
    have e : ∀ L : List Token, (Token.exGe :: (numTokens n ++ varToken v :: L)).map tv ++ r =
        (Token.exGe :: (numTokens n ++ [varToken v])).map tv ++ (L.map tv ++ r) := by
      intro L; simp
    change sw ((Token.exGe :: (numTokens n ++ varToken v :: tokens φ)).map tv ++ r) =
      (Token.exGe :: (numTokens n ++ varToken v :: tokens (renF φ))).map tv ++ sw r
    rw [e, sw_noOrd _ ?_, ih]
    · simp
    · intro u hu
      simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | hu | rfl
      · simp
      · exact noOrd_numTokens n u hu
      · exact noOrd_varToken v

section Semantics

open Lax238815.Semantics

variable {ν κ A : Type}

/-- The structure with the indices `1` and `2` of its distinguished symbols exchanged. -/
def renStruct (𝔄 : Struct ν κ A) : Struct ν κ A where
  rel := 𝔄.rel
  const := 𝔄.const
  ord o := 𝔄.ord (renSym o)

/-- A term has the same value in `renStruct 𝔄` as in `𝔄`. -/
theorem val_renStruct (𝔄 : Struct ν κ A) (g : Var → A) (t : Term κ) :
    (renStruct 𝔄).val g t = 𝔄.val g t := by
  cases t <;> rfl

/-- `renStruct 𝔄` satisfies `renF φ` under `g` exactly if `𝔄` satisfies `φ` under `g`. -/
theorem sat_renF (𝔄 : Struct ν κ A) (φ : Formula ν κ) (g : Var → A) :
    (renStruct 𝔄).Sat g (renF φ) ↔ 𝔄.Sat g φ := by
  induction φ generalizing g with
  | verum => exact Iff.rfl
  | atom a =>
    cases a with
    | eq s t =>
      change (renStruct 𝔄).val g s = (renStruct 𝔄).val g t ↔ 𝔄.val g s = 𝔄.val g t
      rw [val_renStruct, val_renStruct]
    | ord o s t =>
      change 𝔄.ord (renSym (renSym o)) ((renStruct 𝔄).val g s) ((renStruct 𝔄).val g t) ↔
        𝔄.ord o (𝔄.val g s) (𝔄.val g t)
      rw [renSym_renSym, val_renStruct, val_renStruct]
    | rel P ts =>
      change 𝔄.rel P (ts.map ((renStruct 𝔄).val g)) ↔ 𝔄.rel P (ts.map (𝔄.val g))
      rw [show (renStruct 𝔄).val g = 𝔄.val g from funext (val_renStruct 𝔄 g)]
  | neg φ ih => exact not_congr (ih g)
  | and φ ψ ihφ ihψ => exact and_congr (ihφ g) (ihψ g)
  | or φ ψ ihφ ihψ => exact or_congr (ihφ g) (ihψ g)
  | ex v φ ih => exact exists_congr fun a => ih _
  | all v φ ih => exact forall_congr' fun a => ih _
  | exGe n v φ ih =>
    exact exists_congr fun s => and_congr Iff.rfl (forall₂_congr fun a _ => ih _)

/-- If `renSym` maps `O₁` into `O₂` and `𝔄` is ordered for `O₂`, `renStruct 𝔄` is so for `O₁`. -/
theorem ordered_renStruct {O₁ O₂ : Set OrdSym} (hO : ∀ o ∈ O₁, renSym o ∈ O₂)
    (𝔄 : Struct ν κ A) (h : Ordered O₂ 𝔄) : Ordered O₁ (renStruct 𝔄) := by
  refine ⟨fun i hi => h.1 _ (hO _ hi), fun i hi => ?_⟩
  obtain ⟨le, hle, hs, hle'⟩ := h.2 _ (hO _ hi)
  exact ⟨le, hle, hs, fun hi' => hle' (hO _ hi')⟩

/-- If `renSym` maps `O₁` into `O₂` and `FinSat O₂ φ` holds, then so does `FinSat O₁ (renF φ)`. -/
theorem finSat_renF {O₁ O₂ : Set OrdSym} (hO : ∀ o ∈ O₁, renSym o ∈ O₂)
    (φ : Formula ν κ)
    (h : FinSat O₂ φ) : FinSat O₁ (renF φ) := by
  obtain ⟨A, hA, hne, 𝔄, hord, hmod⟩ := h
  exact ⟨A, hA, hne, renStruct 𝔄, ordered_renStruct hO 𝔄 hord,
    fun g => (sat_renF 𝔄 φ g).mpr (hmod g)⟩

end Semantics

/-- `renF φ` has the same free variables as `φ`. -/
theorem freeVars_renF {ν κ : Type} (φ : Formula ν κ) : (renF φ).freeVars = φ.freeVars := by
  induction φ with
  | verum => rfl
  | atom a => cases a <;> rfl
  | neg _ ih => exact ih
  | and φ ψ ihφ ihψ => exact congrArg₂ (· ∪ ·) ihφ ihψ
  | or φ ψ ihφ ihψ => exact congrArg₂ (· ∪ ·) ihφ ihψ
  | ex v φ ih => exact congrArg (· \ {v}) ih
  | all v φ ih => exact congrArg (· \ {v}) ih
  | exGe _ v _ ih => exact congrArg (· \ {v}) ih

/-- `renF φ` has no counting quantifier exactly if `φ` has none. -/
theorem countingFree_renF {ν κ : Type} (φ : Formula ν κ) :
    (renF φ).CountingFree ↔ φ.CountingFree := by
  induction φ with
  | verum => exact Iff.rfl
  | atom a => cases a <;> exact Iff.rfl
  | neg _ ih => exact ih
  | and φ ψ ihφ ihψ => exact and_congr ihφ ihψ
  | or φ ψ ihφ ihψ => exact and_congr ihφ ihψ
  | ex _ _ ih => exact ih
  | all _ _ ih => exact ih
  | exGe _ _ _ _ => exact Iff.rfl

/-- If `ord o s t` is an atom of `renF φ`, then `ord (renSym o) s t` is an atom of `φ`. -/
theorem ord_mem_atoms_renF {ν κ : Type} (φ : Formula ν κ) (o : OrdSym) (s t : Term κ)
    (h : Atom.ord o s t ∈ (renF φ).atoms) : Atom.ord (renSym o) s t ∈ φ.atoms := by
  induction φ with
  | verum => exact h
  | atom a =>
    cases a with
    | eq s' t' => cases h
    | ord o' s' t' =>
      cases h
      rw [renSym_renSym]
      rfl
    | rel P ts => cases h
  | neg φ ih => exact ih h
  | and φ ψ ihφ ihψ => exact h.elim (fun h => Or.inl (ihφ h)) (fun h => Or.inr (ihψ h))
  | or φ ψ ihφ ihψ => exact h.elim (fun h => Or.inl (ihφ h)) (fun h => Or.inr (ihψ h))
  | ex v φ ih => exact ih h
  | all v φ ih => exact ih h
  | exGe n v φ ih => exact ih h

/-- If `renSym` maps `O₂` into `O₁` and `φ` is in `FO²[O₂]`, then `renF φ` is in `FO²[O₁]`. -/
theorem fo2_renF {ν κ : Type} {O₁ O₂ : Set OrdSym} (hO : ∀ o ∈ O₂, renSym o ∈ O₁)
    (φ : Formula ν κ) (h : φ ∈ (FO2 O₂ : Set (Formula ν κ))) :
    renF φ ∈ (FO2 O₁ : Set (Formula ν κ)) := by
  obtain ⟨⟨hs, ho⟩, hc⟩ := h
  refine ⟨⟨?_, ?_⟩, (countingFree_renF φ).mpr hc⟩
  · change (renF φ).freeVars = ∅
    rw [freeVars_renF]
    exact hs
  · rintro o ⟨s, t, hst⟩
    have := hO _ (ho ⟨s, t, ord_mem_atoms_renF φ o s t hst⟩)
    rwa [renSym_renSym] at this

/-- `renSym` maps `{⪯₁, ⪯₂, S₂}` into `{⪯₁, S₁, ⪯₂}`. -/
theorem ren_mem_O :
    ∀ o ∈ O, renSym o ∈ ({OrdSym.le 1, OrdSym.succ 1, OrdSym.le 2} : Set OrdSym) := by
  rintro o (rfl | rfl | rfl) <;> simp [renSym, renIdx]

/-- `renSym` maps `{⪯₁, S₁, ⪯₂}` into `{⪯₁, ⪯₂, S₂}`. -/
theorem ren_mem_O' :
    ∀ o ∈ ({OrdSym.le 1, OrdSym.succ 1, OrdSym.le 2} : Set OrdSym), renSym o ∈ O := by
  rintro o (rfl | rfl | rfl) <;> simp [renSym, renIdx, O]

/-- The word of a list of blocks. -/
def unblk (L : List Blk) : Word := L.flatMap List.Vector.toList

/-- The complete blocks of five bits of a word. -/
def blk (w : Word) : List Blk :=
  (PolyTimeIteration.blocksOfWidth 5 w).flatMap
    (fun u => if hu : u.length = 5 then [⟨u, hu⟩] else [])

/-- The word of `L` has five letters for every block of `L`. -/
theorem length_unblk (L : List Blk) : (unblk L).length = 5 * L.length := by
  induction L with
  | nil => rfl
  | cons b L ih =>
    simp only [unblk, List.flatMap_cons, List.length_append, List.Vector.toList_length,
      List.length_cons] at ih ⊢
    rw [ih]; ring

/-- The word of `L` is the concatenation of the bits of its blocks. -/
theorem unblk_eq (L : List Blk) : unblk L = (L.map List.Vector.toList).flatten := by
  induction L with
  | nil => rfl
  | cons b L ih =>
    simp only [unblk, List.flatMap_cons, List.map_cons, List.flatten_cons] at ih ⊢
    rw [ih]

/-- Cutting the word of a list of blocks into blocks of five gives back the list. -/
theorem blk_unblk (L : List Blk) : blk (unblk L) = L := by
  rw [blk, unblk_eq, PolyTimeIteration.blocksOfWidth_flatten (by norm_num) _ (by simp)]
  induction L with
  | nil => rfl
  | cons b L ih =>
    rw [List.map_cons, List.flatMap_cons, ih]
    split
    · rfl
    · rename_i hb; exact absurd (List.Vector.toList_length b) hb

/-- Every word of length `5 * n` is the word of some list of blocks. -/
theorem exists_unblk (n : ℕ) (w : Word) (hw : w.length = 5 * n) : ∃ L, unblk L = w := by
  induction n generalizing w with
  | zero => exact ⟨[], by simp_all [unblk]⟩
  | succ n ih =>
    obtain ⟨L, hL⟩ := ih (w.drop 5) (by simp [hw]; omega)
    refine ⟨(⟨w.take 5, by simp [hw]⟩ : Blk) :: L, ?_⟩
    change w.take 5 ++ unblk L = w
    rw [hL]
    exact List.take_append_drop 5 w

/-- The word of the blocks of a list of tokens is the concatenation of their bits. -/
theorem unblk_map_tv (l : List Token) : unblk (l.map tv) = l.flatMap Token.bits := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    simp only [unblk, List.map_cons, List.flatMap_cons] at ih ⊢
    rw [ih]
    rfl

/-- The exchange of the indices `1` and `2` on words: on a word whose length is a multiple of
five, `sw` on its blocks; every other word is kept. -/
def rho (w : Word) : Word := if 5 ∣ w.length then unblk (sw (blk w)) else w

/-- `rho` maps the code of `φ` to the code of `renF φ`. -/
theorem rho_code (φ : Formula ℕ ℕ) : rho (code φ) = code (renF φ) := by
  have hc : ∀ ψ : Formula ℕ ℕ, code ψ = unblk ((tokens ψ).map tv) := fun ψ =>
    (unblk_map_tv _).symm
  rw [rho, if_pos ⟨(tokens φ).length, by rw [hc, length_unblk, List.length_map]⟩, hc, hc,
    blk_unblk]
  have h := sw_tokens φ []
  rw [List.append_nil, sw_nil, List.append_nil] at h
  rw [h]

/-- `rho` is an involution: applied twice, it gives back the word. -/
theorem rho_rho (w : Word) : rho (rho w) = w := by
  by_cases hw : 5 ∣ w.length
  · obtain ⟨n, hn⟩ := hw
    obtain ⟨L, rfl⟩ := exists_unblk n w hn
    have h5 : 5 ∣ (unblk L).length := ⟨L.length, length_unblk L⟩
    have e1 : rho (unblk L) = unblk (sw (blk (unblk L))) := if_pos h5
    have e2 : rho (unblk (sw (blk (unblk L)))) =
        unblk (sw (blk (unblk (sw (blk (unblk L)))))) :=
      if_pos ⟨(sw (blk (unblk L))).length, length_unblk _⟩
    rw [e1, e2, blk_unblk, sw_sw, blk_unblk]
  · have e : rho w = w := if_neg hw
    rw [e, e]

/-- Started in `q : Fin 5`, the counting transducer writes on `w` the bit `(q + |w|) % 5 = 0`. -/
theorem transduce_mod (q : Fin 5) (w : Word) :
    PolyTimeClosure.transduce (fun q (_ : Bool) => q + 1) (fun _ _ => ([] : Word))
      (fun q => [decide (q = 0)]) q w = [decide ((q.val + w.length) % 5 = 0)] := by
  induction w generalizing q with
  | nil =>
    simp only [PolyTimeClosure.transduce_nil, List.length_nil, add_zero]
    congr 2
    apply propext
    constructor
    · rintro rfl; rfl
    · intro h; exact Fin.ext (by rw [Nat.mod_eq_of_lt q.2] at h; exact h)
  | cons b w ih =>
    rw [PolyTimeClosure.transduce_cons, ih, List.nil_append]
    have : ((q + 1).val + w.length) % 5 = (q.val + (b :: w).length) % 5 := by
      rw [Fin.val_add]
      simp only [List.length_cons, Fin.val_one]
      omega
    rw [this]

/-- `rho` is computable in polynomial time. -/
theorem polyTime_rho : PolyTime rho := by
  have hχ : PolyTime (fun w : Word => [decide (5 ∣ w.length)]) := by
    refine PolyTimeBasics.polyTime_of_eq (PolyTimeClosure.polyTime_transduce
      (fun q (_ : Bool) => q + 1) (fun _ _ => ([] : Word)) (fun q => [decide (q = 0)])
      (0 : Fin 5)) fun w => ?_
    rw [transduce_mod]
    simp [Nat.dvd_iff_mod_eq_zero]
  have hblk : PolyTime blk :=
    PolyTimeIteration.polyTime_flatMap_blocksOfWidth_vector 5 (fun v => [v])
  have hunblk : PolyTime unblk := PolyTimeClosure.polyTime_flatMap List.Vector.toList
  have hf := PolyTimeBasics.polyTime_comp (PolyTimeBasics.polyTime_comp hblk polyTime_sw)
    hunblk
  refine PolyTimeBasics.polyTime_of_eq (PolyTimeClosure.polyTime_cond hχ hf
    PolyTimeBasics.polyTime_id) fun w => ?_
  by_cases hw : 5 ∣ w.length
  · simp [rho, hw]
  · simp [rho, hw]

end ExpspaceMembership

/-- The finite satisfiability problem for `FO²[{⪯₁, S₁, ⪯₂}]` reduces in polynomial time to
the one for `FO²[{⪯₁, ⪯₂, S₂}]`: the reduction exchanges the indices `1` and `2` of the
distinguished symbols in the code of a sentence.

Paper: "Swapping the two orders, we work with
$\FOt[\set{\lesseq_1, \lesseq_2, \pS_2}]$ instead, where the successor belongs
to the vertical order~$\lesseq_2$."
This sentence stands after the statement of Theorem 6.1, before the definitions of Section 6,
and not in the proof. It is read as a polynomial-time reduction: the paper names none and
only exchanges the two orders.
Paper uses: none -/
theorem ExpspaceMembership.step1 :
    Reduces (finSatProblem {OrdSym.le 1, OrdSym.succ 1, OrdSym.le 2}) (finSatProblem O) := by
  refine ⟨ExpspaceMembership.rho, ExpspaceMembership.polyTime_rho, fun w => ⟨?_, ?_⟩⟩
  · rintro ⟨φ, ⟨hφ, hsat⟩, rfl⟩
    exact ⟨ExpspaceMembership.renF φ,
      ⟨ExpspaceMembership.fo2_renF ExpspaceMembership.ren_mem_O' φ hφ,
        ExpspaceMembership.finSat_renF ExpspaceMembership.ren_mem_O φ hsat⟩,
      (ExpspaceMembership.rho_code φ).symm⟩
  · rintro ⟨ψ, ⟨hψ, hsat⟩, hw⟩
    refine ⟨ExpspaceMembership.renF ψ,
      ⟨ExpspaceMembership.fo2_renF ExpspaceMembership.ren_mem_O ψ hψ,
        ExpspaceMembership.finSat_renF ExpspaceMembership.ren_mem_O' ψ hsat⟩, ?_⟩
    rw [← ExpspaceMembership.rho_code, hw, ExpspaceMembership.rho_rho]

/-- The normal-form procedure for `FO²[{⪯₁, ⪯₂, S₂}]`: a nondeterministic polynomial-time
procedure `T` and constants `c`, `d` such that, on the code of a sentence `φ` of this
fragment, every run outputs the code of a sentence in Scott normal form of size at most
`c * |φ| ^ d`, and `φ` has a finite model exactly if the output of some run has one.

Paper: "Given a sentence, we guess a run of the normal-form procedure in
Fact~\ref{fact:scott}, with output~$\varphi$."
The run itself is guessed by the algorithm of `ExpspaceMembership.step3`: every accepting
run of that algorithm yields a run of `T` on the input.
Paper uses: Lax238815.Scott.scott -/
theorem ExpspaceMembership.step2 :
    ∃ (T : Procedure) (c d : ℕ),
      ∀ φ : Formula ℕ ℕ, φ ∈ (FO2 O : Set (Formula ℕ ℕ)) →
        (∀ y, T.IsRun (code φ) y →
          ∃ ψ : Formula ℕ ℕ, T.output (code φ) y = code ψ ∧
            InNormalForm O ψ ∧ ψ.size ≤ c * φ.size ^ d) ∧
        (FinSat O φ ↔
          ∃ (y : Word) (ψ : Formula ℕ ℕ),
            T.IsRun (code φ) y ∧ T.output (code φ) y = code ψ ∧ FinSat O ψ) := by
  exact Lax238815.Scott.scott O
    (Set.Finite.insert _ (Set.Finite.insert _ (Set.finite_singleton _)))

namespace ExpspaceMembership

section Step3

/-!
### The algorithm of `step3`: line words, tests and expressions

The memory of the algorithm is a word `c = pair y (pair A (pair a D))`. Every test reads it
together with the input `v`, as the *line word* `pair v c`.

* `y` is the guessed run of `T` on `v`. Its output `u = T.output v y` is not stored: every
  test computes it anew from `v` and `y`.
* `A` is a word whose length is the number `2 ^ k` of realised `1`-types, for `k` the number
  of predicates of the sentence coded by `u`. From `|A|` and the number `m` of
  existential conjuncts the tests compute the bound `L` and the number `N = 2L + 1` of names
  `0, …, 2L`; the name `0` is not used.
* `a` is the distinguished element: the length of `a`.
* `D` is the line. Its element block has five bits for every name: whether the name is in the
  domain, and in each of the four sets `B^{δ,η}`. Its pair block has `4 + K0` bits for every
  pair `(b, c)` of names, for `K0` the number of occurrences of predicates in `u`: `⪯₁`, `⪯₂`,
  `S₂`, whether `c` is a recorded witness of `b`, and one bit for every occurrence. The tests
  and the line read off the memory use only the bit of the first occurrence of each
  predicate. The truth of `χ` and of the `χₜ` at a pair is not stored either: it is computed
  from these bits and from the cores of `u`.

The header `HdrP` of a line word says that the memory has this shape, that `v` is the code of
an `FO²[O]`-sentence, that `y` is a run of `T` on `v` whose output `u` is the code of a sentence
in Scott normal form, that `|A| = 2 ^ k`, and that `D` has `5N + N²(4 + K0)` bits. `bitsHd`
and `bitsView` read the numbers and the line off a line word, `decL` turns the view into a
line (`line_sound`), and `encM` writes a line into the memory (`line_complete`).

The three tests, and the conditions of the proof of Theorem 6.1 that they decide:

* the start test `tI` checks the header, `ValidV` and `InitV`: the guessed run of the
  normal-form procedure of Fact 2.1 has a sentence in Scott normal form as output, and the
  first line is an initial processing line, so (L1)–(L3) hold, with at most `L` elements named
  in `{1, …, 2L}`;
* the step test `tS` checks, for two consecutive memories, both headers, the same `y` and the
  same `A`, `ValidV` for both lines and `GlueV`: both lines are such processing lines, and
  together they satisfy (G1)–(G4);
* the final test `tF` checks the header and `FinalV`: the last line is final.

A condition read off a view is equivalent to the condition on the line that the view
represents (`Rep`): `valid_iff`, `init_iff`, `final_iff` and `glue_iff`.

Every test is `decide (Tr e (enc [z]))` for an expression `e` of the language `Ex`. Its values
are words, its numbers are lengths of values, its loops run below such a number, and each of
its applications carries its own proof of polynomial time. `polyTime_ev` proves by induction
on expressions that every expression is computable in polynomial time, so one lemma,
`polyTime_test`, covers the three tests, instead of one closure argument for every bounded
quantifier and count. The lemmas `tr_eHdr`, `tr_eValid`, `tr_eInit`, `tr_eFinal` and
`tr_eGlue` say that the expressions decide the conditions.

The parts come in this order: the language `Ex`, whose loops over a number in unary are those of
`Lax238815Proofs.PolyTimeIteration.Loops`; realised `1`-types; recognising codes, and the shape
of a sentence in Scott normal form; reading the tokens of a formula (with the buffer of
`Lax238815Proofs.TokenReading`), evaluating a quantifier-free formula at a pair, and the keys of
the occurrences of predicates (padded as in `Lax238815Proofs.TokenReading`); the header, the
view, the conditions on views and their equivalence with the conditions on lines; the parts of a
line word and their expressions, the evaluation of the cores, and the expressions of the header
and of the conditions, with the proofs that they decide them; writing a line into the memory;
the sentence in Scott normal form and one line; and the three tests, with soundness,
completeness and the bound `(|y| + |ψ| + L + 1) ^ 6` on the words of an accepting run, for `ψ`
the sentence in Scott normal form.
-/

-- These namespaces stay open until `end Step3`.
open Lax238815.Semantics Lax238815.Types
open Lax238815Proofs.PolyTimeBasics Lax238815Proofs.PolyTimeClosure
open Lax238815Proofs.PolyTimeIteration Polynomial

/-! ### An expression language for functions computable in polynomial time -/

/-- The letters of an environment: bits, and the separator `none`. -/
abbrev Lt : Type := Option Bool

/-- The separator of an environment. -/
def isSep (x : Lt) : Bool := x.isNone

/-- Expressions on binary words. Numbers are read off lengths, truth values are `[true]`. -/
inductive Ex : Type
  /-- The `i`-th entry of the environment. -/
  | var (i : ℕ)
  /-- A fixed word. -/
  | lit (w : Word)
  /-- A function computable in polynomial time, applied to the value of `a`. -/
  | app (f : Word → Word) (hf : PolyTime f) (a : Ex)
  /-- The pair of two values. -/
  | pr (a b : Ex)
  /-- The concatenation of two values. -/
  | cat (a b : Ex)
  /-- The first letters of the value of `a`, as many as `n` writes. -/
  | take (a n : Ex)
  /-- The value of `a` without as many letters as `n` writes. -/
  | drop (a n : Ex)
  /-- The letter of the value of `a` at the place written by `n`, `false` past its end. -/
  | getD (a n : Ex)
  /-- The test that two values are equal. -/
  | eqw (a b : Ex)
  /-- The test that the value of `a` is not longer than that of `b`. -/
  | lenle (a b : Ex)
  /-- The value of `a` if `c` holds, else that of `b`. -/
  | ite (c a b : Ex)
  /-- The product of the numbers written by `a` and `b`. -/
  | mul (a b : Ex)
  /-- The values of `b` for every number `c` below the one written by `n`, concatenated, with
  `c` in unary added as the last entry of the environment. -/
  | loop (n b : Ex)

/-- The value of an expression in an environment. -/
def ev : Ex → List Lt → Word
  | .var i, u => (beforeSep isSep ((afterSep isSep)^[i] u)).filterMap id
  | .lit w, _ => w
  | .app f _ a, u => f (ev a u)
  | .pr a b, u => pair (ev a u) (ev b u)
  | .cat a b, u => ev a u ++ ev b u
  | .take a n, u => (ev a u).take (ev n u).length
  | .drop a n, u => (ev a u).drop (ev n u).length
  | .getD a n, u => [(ev a u).getD (ev n u).length false]
  | .eqw a b, u => [decide (ev a u = ev b u)]
  | .lenle a b, u => [decide ((ev a u).length ≤ (ev b u).length)]
  | .ite c a b, u => if ev c u = [true] then ev a u else ev b u
  | .mul a b, u => List.replicate ((ev a u).length * (ev b u).length) true
  | .loop n b, u => (List.range (ev n u).length).flatMap
      (fun c => ev b (u ++ List.replicate c (some true) ++ [none]))

/-- Iterating a function computable in polynomial time a fixed number of times. -/
theorem polyTime_iterate_fixed {Γ : Type} [Fintype Γ] {f : List Γ → List Γ} (hf : PolyTime f)
    (i : ℕ) : PolyTime (f^[i]) := by
  induction i with
  | zero => exact polyTime_id
  | succ i ih =>
    exact polyTime_of_eq (polyTime_comp hf ih) fun w => (Function.iterate_succ_apply f i w).symm

/-- Every expression is computable in polynomial time. -/
theorem polyTime_ev (e : Ex) : PolyTime (ev e) := by
  induction e with
  | var i =>
    exact polyTime_comp (polyTime_comp (polyTime_iterate_fixed (polyTime_afterSep isSep) i)
      (polyTime_beforeSep isSep)) (polyTime_filterMap id)
  | lit w => exact polyTime_const w
  | app f hf a ha => exact polyTime_comp ha hf
  | pr a b ha hb => exact polyTime_pair ha hb
  | cat a b ha hb => exact polyTime_append ha hb
  | take a n ha hn => exact polyTime_take_length ha hn
  | drop a n ha hn => exact polyTime_drop_length ha hn
  | getD a n ha hn =>
    exact polyTime_of_eq (polyTime_comp (polyTime_drop_length ha hn)
      (polyTime_ofHead fun o => [o.getD false]))
      fun w => by simp [ev, List.head?_drop, List.getD_eq_getElem?_getD]
  | eqw a b ha hb => exact polyTime_decide_eq ha hb
  | lenle a b ha hb => exact polyTime_decide_length_le ha hb
  | ite c a b hc ha hb => exact polyTime_cond hc ha hb
  | mul a b ha hb => exact polyTime_replicate_length_mul ha hb true
  | loop n b hn hb =>
    have hconv : PolyTime (fun u : List (Unit ⊕ Lt) =>
        rights u ++ (lefts u).map (fun _ => (some true : Lt)) ++ [none]) :=
      polyTime_append_const (polyTime_append (polyTime_filterMap _)
        (polyTime_comp (polyTime_filterMap _) (polyTime_map _))) [none]
    refine polyTime_of_eq (polyTime_rangeFlatMap (polyNat_length hn)
      (polyTime_comp hconv hb)) fun u => ?_
    simp [ev]

/-! ### Environments -/

/-- An environment: its entries, each followed by the separator. -/
def enc (xs : List Word) : List Lt := xs.flatMap (fun x => x.map some ++ [none])

/-- Dropping the first word of an environment. -/
theorem afterSep_enc (x : Word) (xs : List Word) : afterSep isSep (enc (x :: xs)) = enc xs := by
  simp only [enc, List.flatMap_cons, List.append_assoc, afterSep]
  induction x with
  | nil => rfl
  | cons b x ih => simpa [isSep] using ih

/-- The first word of an environment. -/
theorem beforeSep_enc (x : Word) (xs : List Word) :
    (beforeSep isSep (enc (x :: xs))).filterMap id = x := by
  simp only [enc, List.flatMap_cons, List.append_assoc, beforeSep]
  induction x with
  | nil => rfl
  | cons b x ih => simpa [isSep] using ih

/-- Dropping the first words of an environment. -/
theorem iterate_afterSep_enc (i : ℕ) (xs : List Word) :
    (afterSep isSep)^[i] (enc xs) = enc (xs.drop i) := by
  induction i generalizing xs with
  | zero => rfl
  | succ i ih =>
    cases xs with
    | nil => simpa [enc, afterSep] using ih []
    | cons x xs => rw [Function.iterate_succ_apply, afterSep_enc, ih]; rfl

/-- The value of a variable. -/
@[simp] theorem ev_var (i : ℕ) (xs : List Word) : ev (.var i) (enc xs) = xs.getD i [] := by
  simp only [ev, iterate_afterSep_enc]
  rcases h : xs.drop i with _ | ⟨x, r⟩
  · rw [List.drop_eq_nil_iff] at h
    rw [List.getD_eq_default _ _ h]
    rfl
  · rw [beforeSep_enc, List.getD_eq_getElem?_getD, ← List.head?_drop, h]
    rfl

/-- The value of a loop. -/
@[simp] theorem ev_loop (n b : Ex) (xs : List Word) :
    ev (.loop n b) (enc xs) = (List.range (ev n (enc xs)).length).flatMap
      (fun c => ev b (enc (xs ++ [List.replicate c true]))) := by
  simp [ev, enc]

/-! ### Truth values and numbers in expressions -/

/-- An expression holds in an environment: its value is `[true]`. -/
def Tr (e : Ex) (u : List Lt) : Prop := ev e u = [true]

/-- The number written by an expression: the length of its value. -/
def nv (e : Ex) (u : List Lt) : ℕ := (ev e u).length

/-- Truth. -/
def tt : Ex := .lit [true]
/-- Falsity. -/
def ff : Ex := .lit [false]
/-- Negation. -/
def bnot (a : Ex) : Ex := .ite a ff tt
/-- Conjunction. -/
def band (a b : Ex) : Ex := .ite a b ff
/-- Disjunction. -/
def bor (a b : Ex) : Ex := .ite a tt b
/-- Implication. -/
def bimp (a b : Ex) : Ex := .ite a b tt
/-- Equivalence. -/
def biff (a b : Ex) : Ex := band (bimp a b) (bimp b a)
/-- A bounded universal test; the new variable is the last entry of the environment. -/
def ball (n b : Ex) : Ex := .eqw (.loop n (.ite b (.lit []) tt)) (.lit [])
/-- A bounded existential test. -/
def bany (n b : Ex) : Ex := bnot (ball n (bnot b))
/-- The number of values below `n` that pass a test. -/
def cnt (n b : Ex) : Ex := .loop n (.ite b tt (.lit []))
/-- A constant number. -/
def num (k : ℕ) : Ex := .lit (List.replicate k true)
/-- Comparison of numbers. -/
def blt (a b : Ex) : Ex := .lenle (.cat a tt) b
/-- Equality of numbers. -/
def beqn (a b : Ex) : Ex := band (.lenle a b) (.lenle b a)
/-- Sum of numbers. -/
def add (a b : Ex) : Ex := .cat a b

/-- The truth of an expression is decidable. -/
instance (e : Ex) (u : List Lt) : Decidable (Tr e u) := inferInstanceAs (Decidable (_ = _))

section

variable {u : List Lt} {a b c n : Ex}

/-- The value of a comparison of words. -/
@[simp] theorem ev_eqw : ev (.eqw a b) u = [decide (ev a u = ev b u)] := rfl
/-- The value of a choice: the value of the first branch if the condition holds, else of the
second. -/
@[simp] theorem ev_ite : ev (.ite c a b) u = if ev c u = [true] then ev a u else ev b u := rfl
/-- The value of a literal is the literal. -/
@[simp] theorem ev_lit (w : Word) : ev (.lit w) u = w := rfl
/-- The value of an application is the function applied to the value of the argument. -/
@[simp] theorem ev_app (f : Word → Word) (hf : PolyTime f) : ev (.app f hf a) u = f (ev a u) :=
  rfl
/-- The value of a pair. -/
@[simp] theorem ev_pr : ev (.pr a b) u = pair (ev a u) (ev b u) := rfl
/-- The value of a concatenation is the concatenation of the values. -/
@[simp] theorem ev_cat : ev (.cat a b) u = ev a u ++ ev b u := rfl
/-- The value of `take a n` is the first letters of the value of `a`, as many as `n` writes. -/
@[simp] theorem ev_take : ev (.take a n) u = (ev a u).take (nv n u) := rfl
/-- The value of `drop a n` is the value of `a` without as many letters as `n` writes. -/
@[simp] theorem ev_drop : ev (.drop a n) u = (ev a u).drop (nv n u) := rfl

/-- The true test. -/
@[simp] theorem tr_tt : Tr tt u := rfl

/-- The truth of a negation. -/
@[simp] theorem tr_bnot : Tr (bnot a) u ↔ ¬ Tr a u := by
  unfold Tr bnot; by_cases h : ev a u = [true] <;> simp [ev, h, tt, ff]

/-- The truth of a conjunction. -/
@[simp] theorem tr_band : Tr (band a b) u ↔ Tr a u ∧ Tr b u := by
  unfold Tr band; by_cases h : ev a u = [true] <;> simp [ev, h, ff]

/-- The truth of a disjunction. -/
@[simp] theorem tr_bor : Tr (bor a b) u ↔ Tr a u ∨ Tr b u := by
  unfold Tr bor; by_cases h : ev a u = [true] <;> simp [ev, h, tt]

/-- The truth of an implication. -/
@[simp] theorem tr_bimp : Tr (bimp a b) u ↔ (Tr a u → Tr b u) := by
  unfold Tr bimp; by_cases h : ev a u = [true] <;> simp [ev, h, tt]

/-- The truth of an equivalence. -/
@[simp] theorem tr_biff : Tr (biff a b) u ↔ (Tr a u ↔ Tr b u) := by
  simp only [biff, tr_band, tr_bimp]; tauto

/-- The truth of a choice. -/
@[simp] theorem tr_ite : Tr (.ite c a b) u ↔ (Tr c u ∧ Tr a u) ∨ (¬ Tr c u ∧ Tr b u) := by
  unfold Tr; by_cases h : ev c u = [true] <;> simp [ev, h]

/-- The truth of a comparison of lengths. -/
@[simp] theorem tr_lenle : Tr (.lenle a b) u ↔ nv a u ≤ nv b u := by simp [Tr, ev, nv]
/-- The truth of a strict comparison of numbers. -/
@[simp] theorem tr_blt : Tr (blt a b) u ↔ nv a u < nv b u := by
  simp [blt, Tr, ev, nv, tt]
/-- The truth of an equality of numbers. -/
@[simp] theorem tr_beqn : Tr (beqn a b) u ↔ nv a u = nv b u := by
  simp only [beqn, tr_band, tr_lenle]; omega
/-- The truth of an equality of words. -/
@[simp] theorem tr_eqw : Tr (.eqw a b) u ↔ ev a u = ev b u := by simp [Tr, ev]
/-- The truth of a bit: the letter of the value of `a` at the place written by `n` is
`true`. -/
@[simp] theorem tr_getD : Tr (.getD a n) u ↔ (ev a u).getD (nv n u) false = true := by
  simp [Tr, ev, nv]

/-- The truth of a bounded universal test. -/
theorem tr_ball (xs : List Word) : Tr (ball n b) (enc xs) ↔
    ∀ k < nv n (enc xs), Tr b (enc (xs ++ [List.replicate k true])) := by
  simp only [Tr, ball, ev_eqw, ev_loop, ev_ite, nv, ev_lit, tt]
  simp only [List.cons.injEq, and_true, decide_eq_true_eq, List.flatMap_eq_nil_iff,
    List.mem_range]
  refine forall₂_congr fun k _ => ?_
  by_cases h : ev b (enc (xs ++ [List.replicate k true])) = [true] <;> simp [h]

/-- The truth of a bounded existential test. -/
theorem tr_bany (xs : List Word) : Tr (bany n b) (enc xs) ↔
    ∃ k < nv n (enc xs), Tr b (enc (xs ++ [List.replicate k true])) := by
  simp only [bany, tr_bnot, tr_ball]
  push Not
  rfl

/-- The number of values that pass a test. -/
theorem nv_cnt (xs : List Word) : nv (cnt n b) (enc xs) =
    ((List.range (nv n (enc xs))).filter
      (fun k => decide (Tr b (enc (xs ++ [List.replicate k true]))))).length := by
  simp only [nv, cnt, ev_loop]
  induction (ev n (enc xs)).length with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, List.filter_append, List.length_append,
      List.length_append, ih]
    by_cases h : Tr b (enc (xs ++ [List.replicate k true]))
    · have h' : ev b (enc (xs ++ [List.replicate k true])) = [true] := h
      simp [ev_ite, h', h, tt]
    · have h' : ¬ ev b (enc (xs ++ [List.replicate k true])) = [true] := h
      simp [ev_ite, h', h]

/-- The number of a constant. -/
@[simp] theorem nv_num (k : ℕ) : nv (num k) u = k := by simp [nv, num]
/-- The number written by a sum is the sum of the numbers. -/
@[simp] theorem nv_add : nv (add a b) u = nv a u + nv b u := by simp [nv, add]
/-- The number written by a product is the product of the numbers. -/
@[simp] theorem nv_mul : nv (.mul a b) u = nv a u * nv b u := by simp [nv, ev]

/-- A test written by an expression on its input is computable in polynomial time. -/
theorem polyTime_test (e : Ex) : PolyTime (fun z : Word => [decide (Tr e (enc [z]))]) := by
  have hz : PolyTime (fun z : Word => enc [z]) := by
    have : ∀ z : Word, enc [z] = z.map some ++ [none] := fun z => by simp [enc]
    exact polyTime_of_eq (polyTime_append_const (polyTime_map some) [none]) fun z => (this z).symm
  refine polyTime_of_eq (polyTime_comp hz (polyTime_ev (.eqw e tt))) fun z => ?_
  rfl

end

/-! ### Atoms of the signature and realised `1`-types -/

/-- With no constants in `φ`, every term of an atom in `x` over its signature is `x`. -/
theorem term_eq_x_of_mem_sigAtoms {φ : Formula ℕ ℕ} (hc : φ.consts = ∅) {α : Atom ℕ ℕ}
    (hα : α ∈ sigAtoms O φ {Var.x}) : ∀ t ∈ α.terms, t = .var .x := by
  intro t ht
  cases t with
  | var v =>
    have hv : v ∈ α.vars := ⟨.var v, ht, rfl⟩
    have := hα.2.2 hv
    simp only [Set.mem_singleton_iff] at this
    rw [this]
  | const c =>
    have hcα : c ∈ α.consts := ⟨.const c, ht, rfl⟩
    have := hα.2.1 hcα
    rw [hc] at this
    exact absurd this (Set.notMem_empty c)

/-- A list all of whose entries are `x` is `x` repeated as often as its length. -/
theorem eq_replicate_x {ts : List (Term ℕ)} (h : ∀ t ∈ ts, t = .var .x) :
    ts = List.replicate ts.length (.var .x) :=
  List.eq_replicate_iff.2 ⟨rfl, h⟩

/-- Under `asg a a`, the list `x, …, x` evaluates to `a, …, a`. -/
theorem map_val_replicate_x {A : Type} (𝔄 : Struct ℕ ℕ A) (a : A) (n : ℕ) :
    (List.replicate n (Term.var Var.x : Term ℕ)).map (𝔄.val (asg a a)) = List.replicate n a := by
  simp [List.map_replicate, Struct.val, asg]

/-- The atom `o(x, x)` with `o ∈ O` is an atom in `x` over the signature of `φ`. -/
theorem ord_mem_sigAtoms {φ : Formula ℕ ℕ} {o : OrdSym} (ho : o ∈ O) :
    (Atom.ord o (.var .x) (.var .x) : Atom ℕ ℕ) ∈ sigAtoms O φ {Var.x} := by
  refine ⟨ho, ?_, ?_⟩
  · rintro c ⟨t, ht, hct⟩
    simp only [Atom.terms, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl <;> simp [Term.consts] at hct
  · rintro v ⟨t, ht, hvt⟩
    simp only [Atom.terms, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl <;> simpa [Term.vars] using hvt

/-- The atom `P(x, …, x)` for a predicate `(P, n)` of `φ` is an atom in `x` over its
signature. -/
theorem rel_mem_sigAtoms {φ : Formula ℕ ℕ} {p : ℕ × ℕ} (hp : p ∈ φ.preds) :
    (Atom.rel p.1 (List.replicate p.2 (.var .x)) : Atom ℕ ℕ) ∈ sigAtoms O φ {Var.x} := by
  refine ⟨by simpa [SymbolInSig] using hp, ?_, ?_⟩
  · rintro c ⟨t, ht, hct⟩
    simp only [Atom.terms, List.mem_replicate] at ht
    rw [ht.2] at hct
    simp [Term.consts] at hct
  · rintro v ⟨t, ht, hvt⟩
    simp only [Atom.terms, List.mem_replicate] at ht
    rw [ht.2] at hvt
    simpa [Term.vars] using hvt

/-- Two elements have the same `1`-type over the signature of a sentence without constants
exactly if they agree on the distinguished symbols and on the predicates of the sentence, each
applied to the element repeated as often as its arity. -/
theorem tp1_eq_iff {φ : Formula ℕ ℕ} (hc : φ.consts = ∅) {A B : Type} (𝔄 : Struct ℕ ℕ A)
    (𝔅 : Struct ℕ ℕ B) (a : A) (b : B) :
    tp1 O φ 𝔄 a = tp1 O φ 𝔅 b ↔
      (∀ o ∈ O, (𝔄.ord o a a ↔ 𝔅.ord o b b)) ∧
      (∀ p ∈ φ.preds, (𝔄.rel p.1 (List.replicate p.2 a) ↔ 𝔅.rel p.1 (List.replicate p.2 b))) := by
  constructor
  · intro h
    refine ⟨fun o ho => ?_, fun p hp => ?_⟩
    · have := congrArg (fun τ => (Atom.ord o (.var .x) (.var .x) : Atom ℕ ℕ) ∈ τ) h
      simpa [tp1, ord_mem_sigAtoms ho, Struct.HoldsAtom, Struct.val, asg] using this
    · have := congrArg
        (fun τ => (Atom.rel p.1 (List.replicate p.2 (.var .x)) : Atom ℕ ℕ) ∈ τ) h
      simpa [tp1, rel_mem_sigAtoms hp, Struct.HoldsAtom, Struct.val, asg] using this
  · rintro ⟨ho, hp⟩
    ext α
    simp only [tp1, Set.mem_ofPred_eq, and_congr_right_iff]
    intro hα
    have hx := term_eq_x_of_mem_sigAtoms hc hα
    cases α with
    | eq s t =>
      simp only [Atom.terms, List.mem_cons, List.not_mem_nil, or_false] at hx
      rw [hx s (Or.inl rfl), hx t (Or.inr rfl)]
      simp [Struct.HoldsAtom]
    | ord o s t =>
      simp only [Atom.terms, List.mem_cons, List.not_mem_nil, or_false] at hx
      rw [hx s (Or.inl rfl), hx t (Or.inr rfl)]
      exact ho o hα.1
    | rel P ts =>
      have hts : ts = List.replicate ts.length (.var .x) := eq_replicate_x hx
      have hP : (P, ts.length) ∈ φ.preds := hα.1
      rw [hts]
      simp only [Struct.HoldsAtom, map_val_replicate_x]
      exact hp _ hP

/-- A structure on `Unit` in which every `⪯ᵢ` holds and no `Sᵢ` holds is ordered. -/
theorem ordered_unit (O' : Set OrdSym) (𝔘 : Struct ℕ ℕ Unit) (h1 : ∀ i, 𝔘.ord (.le i) () ())
    (h2 : ∀ i, ¬ 𝔘.ord (.succ i) () ()) : Ordered O' 𝔘 := by
  have hlin : ∀ i, IsLinOrd (𝔘.ord (.le i)) := fun i =>
    ⟨fun _ => h1 i, fun _ _ _ _ => rfl, fun _ _ _ _ _ => h1 i, fun _ _ => Or.inl (h1 i)⟩
  refine ⟨fun i _ => hlin i, fun i _ => ⟨𝔘.ord (.le i), hlin i, ?_, fun _ => rfl⟩⟩
  funext u v
  apply propext
  constructor
  · intro h
    exact absurd h (h2 i)
  · rintro ⟨⟨_, hn⟩, _⟩
    exact absurd (h1 i) hn

/-- An element at which both orders are reflexive and the successor is irreflexive has the
`1`-type of the element of a one-element structure that agrees with it on the predicates. -/
theorem tp1_eq_unit {φ : Formula ℕ ℕ} (hc : φ.consts = ∅) {U : Type} (𝔄 : Struct ℕ ℕ U)
    (a : U) (h1 : 𝔄.ord (.le 1) a a) (h2 : 𝔄.ord (.le 2) a a) (h3 : ¬ 𝔄.ord (.succ 2) a a)
    (𝔘 : Struct ℕ ℕ Unit) (u1 : ∀ i, 𝔘.ord (.le i) () ()) (u2 : ∀ i, ¬ 𝔘.ord (.succ i) () ())
    (hr : ∀ p ∈ φ.preds,
      (𝔄.rel p.1 (List.replicate p.2 a) ↔ 𝔘.rel p.1 (List.replicate p.2 ()))) :
    tp1 O φ 𝔄 a = tp1 O φ 𝔘 () := by
  refine (tp1_eq_iff hc 𝔄 𝔘 a ()).2 ⟨fun o ho => ?_, hr⟩
  simp only [O, Set.mem_insert_iff, Set.mem_singleton_iff] at ho
  rcases ho with rfl | rfl | rfl
  · exact iff_of_true h1 (u1 1)
  · exact iff_of_true h2 (u1 2)
  · exact iff_of_false h3 (u2 2)

/-- In an ordered structure, both orders are reflexive and the successor is irreflexive. -/
theorem ordered_at {U : Type} {𝔄 : Struct ℕ ℕ U} (hord : Ordered O 𝔄) (a : U) :
    𝔄.ord (.le 1) a a ∧ 𝔄.ord (.le 2) a a ∧ ¬ 𝔄.ord (.succ 2) a a := by
  refine ⟨(hord.1 1 (by simp [O])).refl a, (hord.1 2 (by simp [O])).refl a, ?_⟩
  obtain ⟨le, _, heq, _⟩ := hord.2 2 (by simp [O])
  rw [heq]
  exact fun h => h.1.2 h.1.1

/-- An element at which both orders are reflexive and the successor is irreflexive has a
`1`-type realised in a finite ordered structure. -/
theorem tp1_mem_oneTypes {φ : Formula ℕ ℕ} (hc : φ.consts = ∅) {U : Type} (𝔄 : Struct ℕ ℕ U)
    (a : U) (h1 : 𝔄.ord (.le 1) a a) (h2 : 𝔄.ord (.le 2) a a) (h3 : ¬ 𝔄.ord (.succ 2) a a) :
    tp1 O φ 𝔄 a ∈ oneTypes O φ := by
  let 𝔘 : Struct ℕ ℕ Unit :=
    ⟨fun P ts => 𝔄.rel P (ts.map fun _ => a), fun _ => (), fun o _ _ => ∃ i, o = .le i⟩
  have u1 : ∀ i, 𝔘.ord (.le i) () () := fun i => ⟨i, rfl⟩
  have u2 : ∀ i, ¬ 𝔘.ord (.succ i) () () := by simp [𝔘]
  refine ⟨Unit, inferInstance, inferInstance, 𝔘, (), ordered_unit O 𝔘 u1 u2,
    tp1_eq_unit hc 𝔄 a h1 h2 h3 𝔘 u1 u2 fun p _ => ?_⟩
  simp [𝔘, List.map_replicate]

/-- A sentence without constants and with finitely many predicates has `2 ^ k` realised
`1`-types, for `k` the number of its predicates (with their arities). -/
theorem ncard_oneTypes {φ : Formula ℕ ℕ} (hc : φ.consts = ∅) (hf : φ.preds.Finite) :
    (oneTypes O φ).ncard = 2 ^ φ.preds.ncard := by
  obtain ⟨F, hF⟩ : ∃ F : Set (ℕ × ℕ) → Struct ℕ ℕ Unit, ∀ S,
      (∀ i, (F S).ord (.le i) () ()) ∧ (∀ i, ¬ (F S).ord (.succ i) () ()) ∧
        ∀ P ts, ((F S).rel P ts ↔ (P, ts.length) ∈ S) :=
    ⟨fun S => ⟨fun P ts => (P, ts.length) ∈ S, fun _ => (), fun o _ _ => ∃ i, o = .le i⟩,
      fun _ => ⟨fun i => ⟨i, rfl⟩, by simp, fun _ _ => Iff.rfl⟩⟩
  have key : oneTypes O φ = (fun S => tp1 O φ (F S) ()) '' 𝒫 φ.preds := by
    ext τ
    constructor
    · rintro ⟨A, _, _, 𝔄, a, hord, rfl⟩
      obtain ⟨h1, h2, h3⟩ := ordered_at hord a
      refine ⟨{p ∈ φ.preds | 𝔄.rel p.1 (List.replicate p.2 a)}, fun p hp => hp.1, ?_⟩
      refine (tp1_eq_unit hc 𝔄 a h1 h2 h3 (F _) (hF _).1 (hF _).2.1 fun p hp => ?_).symm
      simp [(hF _).2.2, hp]
    · rintro ⟨S, -, rfl⟩
      exact ⟨Unit, inferInstance, inferInstance, F S, (), ordered_unit O _ (hF S).1 (hF S).2.1,
        rfl⟩
  have inj : Set.InjOn (fun S => tp1 O φ (F S) ()) (𝒫 φ.preds) := by
    intro S hS T hT hST
    have h := ((tp1_eq_iff hc (F S) (F T) () ()).1 hST).2
    ext p
    constructor
    · intro hp
      simpa [(hF _).2.2, hp] using h p (hS hp)
    · intro hp
      simpa [(hF _).2.2, hp] using h p (hT hp)
  rw [key, inj.ncard_image, Set.ncard_powerset _ hf]

/-- The number of places of a list holding an entry that does not occur before is the number
of distinct entries. -/
theorem card_toFinset_eq_firsts {α : Type} [DecidableEq α] (l : List α) :
    l.toFinset.card =
      ((List.range l.length).filter (fun i => decide (∀ j < i, l[j]? ≠ l[i]?))).length := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l a ih =>
    have hL : (l ++ [a]).toFinset.card = l.toFinset.card + if a ∈ l then 0 else 1 := by
      by_cases ha : a ∈ l
      · simp [List.toFinset_append, ha]
      · simp [List.toFinset_append, ha]
    have hpre : (List.range l.length).filter
          (fun i => decide (∀ j < i, (l ++ [a])[j]? ≠ (l ++ [a])[i]?)) =
        (List.range l.length).filter (fun i => decide (∀ j < i, l[j]? ≠ l[i]?)) := by
      refine List.filter_congr fun i hi => ?_
      rw [List.mem_range] at hi
      rw [List.getElem?_append_left hi]
      simp only [decide_eq_decide]
      refine forall_congr' fun j => imp_congr_right fun hj => ?_
      rw [List.getElem?_append_left (hj.trans hi)]
    have hlast : (∀ j < l.length, (l ++ [a])[j]? ≠ (l ++ [a])[l.length]?) ↔ a ∉ l := by
      simp only [List.getElem?_concat_length, List.mem_iff_getElem?]
      constructor
      · rintro h ⟨j, hj⟩
        have hjl : j < l.length := (List.getElem?_eq_some_iff.1 hj).1
        exact h j hjl (by rw [List.getElem?_append_left hjl, hj])
      · intro h j hj hja
        rw [List.getElem?_append_left hj] at hja
        exact h ⟨j, hja⟩
    rw [hL, ih, List.length_append, List.length_singleton, List.range_succ, List.filter_append,
      List.length_append, hpre]
    congr 1
    by_cases ha : a ∈ l
    · rw [List.filter_cons_of_neg (by simpa using fun h => hlast.1 h ha)]
      simp [ha]
    · rw [List.filter_cons_of_pos (by simpa using hlast.2 ha)]
      simp [ha]

/-- The number of numbers below `N` with a property is the length of the filtered range. -/
theorem ncard_lt_eq {N : ℕ} (p : ℕ → Prop) [DecidablePred p] :
    {n | n < N ∧ p n}.ncard = ((List.range N).filter (fun n => decide (p n))).length := by
  have h : {n | n < N ∧ p n} = ↑((List.range N).filter (fun n => decide (p n))).toFinset := by
    ext n
    simp
  rw [h, Set.ncard_coe_finset, List.toFinset_card_of_nodup (List.nodup_range.filter _)]

-- These namespaces and the local instances below stay open until `end Step3`.
open Lax238815Proofs.CodeFacts
open Lax238815Proofs.StepsOnTokens (dec pt_dec dec_bits dec_code)
open Lax238815Proofs.CodeRecogniser (stkStep polyTime_stk polyTime_foldl_stkStep
  foldl_stkStep_eq_nil_iff OrdLetter encOrdState ordOk ordOk_encOrdState ordStepW
  encOrdState_scan polyTime_ordRunT)

attribute [local instance] StepsOnTokens.tokFintype tokenDecEq

/-! ### Recognising codes of formulas whose distinguished symbols are in `{⪯₁, ⪯₂, S₂}` -/

/-- The table of the distinguished symbols `⪯₁`, `⪯₂` and `S₂`, read as by the pass over the
tokens. -/
def ordTable (x : Bool × List Bool) : Bool :=
  decide (x = (false, [true]) ∨ x = (false, [true, false]) ∨ x = (true, [true, false]))

/-- The table holds exactly the symbols `⪯₁`, `⪯₂` and `S₂`. -/
theorem ordTable_iff (o : OrdSym) : ordTable (encOrd o) = true ↔ o ∈ O := by
  have h₁ : Nat.bits 1 = [true] := by simp
  have h₂ : Nat.bits 2 = [false, true] := by decide
  have hO : o ∈ O ↔ o = OrdSym.le 1 ∨ o = OrdSym.le 2 ∨ o = OrdSym.succ 2 := Iff.rfl
  rw [hO]
  cases o with
  | le i =>
    simp only [ordTable, encOrd, decide_eq_true_eq, Prod.mk.injEq, true_and, false_and,
      Bool.false_eq_true, or_false, OrdSym.le.injEq, reduceCtorEq]
    constructor
    · rintro (h | h)
      · left
        have h' : i.bits = [true] := by simpa using congrArg List.reverse h
        exact nat_bits_injective (h'.trans h₁.symm)
      · right
        have h' : i.bits = [false, true] := by simpa using congrArg List.reverse h
        exact nat_bits_injective (h'.trans h₂.symm)
    · rintro (rfl | rfl)
      · rw [h₁]; simp
      · rw [h₂]; simp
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
symbol read is `⪯₁`, `⪯₂` or `S₂`. -/
def ordGood (acc : List OrdLetter) : Bool :=
  decide (acc = [Sum.inl (none, true)]) ||
    (decide (acc = [Sum.inl (some false, true), Sum.inr true]) ||
      (decide (acc = [Sum.inl (some false, true), Sum.inr true, Sum.inr false]) ||
        decide (acc = [Sum.inl (some true, true), Sum.inr true, Sum.inr false])))

/-- At a stop token the answer on words is the answer of the pass. -/
theorem ordGood_encOrdState (s : OrdState) :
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
theorem polyTime_ordGood : PolyTime (fun acc : List OrdLetter => [ordGood acc]) :=
  SpaceBridge.polyTime_test_or (polyTime_decide_eq polyTime_id (polyTime_const _))
    (SpaceBridge.polyTime_test_or (polyTime_decide_eq polyTime_id (polyTime_const _))
      (SpaceBridge.polyTime_test_or (polyTime_decide_eq polyTime_id (polyTime_const _))
        (polyTime_decide_eq polyTime_id (polyTime_const _))))

/-- The test that a word is the code of a good formula whose distinguished symbols are in
`O`: the stack machine accepts its tokens, the tokens write the word back, and the pass over
the tokens succeeds. -/
def codeTest (p : Opts) (b : Bnd) (w : Word) : Bool :=
  decide ((dec w).foldl (fun acc t => stkStep p t acc) [some (Obl.form b)] = []) &&
    (decide ((dec w).flatMap Token.bits = w) &&
      ordOk ((dec w).foldl (fun acc t => ordStepW ordGood t acc)
        (encOrdState (none, true))).head?)

/-- The test for codes is computable in polynomial time. -/
theorem polyTime_codeTest (p : Opts) (b : Bnd) : PolyTime (fun w => [codeTest p b w]) :=
  SpaceBridge.polyTime_test_and
    (polyTime_stk p b)
    (SpaceBridge.polyTime_test_and
      (polyTime_decide_eq (polyTime_flatMap_comp pt_dec Token.bits) polyTime_id)
      (polyTime_comp (polyTime_comp pt_dec (polyTime_ordRunT polyTime_ordGood))
        (polyTime_headTest ordOk)))

/-- The test for codes accepts exactly the codes of the good formulas whose distinguished
symbols are in `O`. -/
theorem codeTest_iff (p : Opts) (b : Bnd) (w : Word) :
    codeTest p b w = true ↔ ∃ φ, Good p b φ ∧ φ.ordSyms ⊆ O ∧ code φ = w := by
  simp only [codeTest, Bool.and_eq_true, decide_eq_true_eq, foldl_stkStep_eq_nil_iff]
  rw [← encOrdState_scan ordGood_encOrdState, ordOk_encOrdState]
  constructor
  · rintro ⟨⟨φ, hφ, ht⟩, hw, hord⟩
    rw [ht] at hord
    refine ⟨φ, hφ, (ordScan_tokens_iff ordTable_iff φ).1 hord, ?_⟩
    rw [← hw, ht]
    rfl
  · rintro ⟨φ, hφ, hord, rfl⟩
    rw [dec_code]
    exact ⟨⟨φ, hφ, rfl⟩, rfl, (ordScan_tokens_iff ordTable_iff φ).2 hord⟩

/-! ### The shape of a sentence in Scott normal form -/

/-- Whether a token is `∃`. -/
def isExTok : Token → Bool
  | .ex => true
  | _ => false

/-- Whether a token is a quantifier. -/
def isQTok : Token → Bool
  | .ex | .all | .exGe => true
  | _ => false

/-- The first five tokens of a sentence in Scott normal form: `∧ ∀x ∀y`. -/
def tokFP : List Token := [.and, .all, .x, .all, .y]

/-- The tokens after `∃` of an existential conjunct: `y ∧ ¬ x = y`. -/
def tokMP : List Token := [.y, .and, .neg, .eq, .x, .y]

/-- The tokens before `∃` of a further existential conjunct: `∧ ∀x`. -/
def tokMS : List Token := [.and, .all, .x]

/-- The existential conjunct for a quantifier-free `χᵢ`. -/
def wrap (c : Formula ℕ ℕ) : Formula ℕ ℕ :=
  .all .x (.ex .y (.and (.neg (Formula.eq Term.x Term.y)) c))

/-- The tokens of a sentence in Scott normal form. -/
theorem tokens_scott {m : ℕ} (χ : Formula ℕ ℕ) (χs : Fin m → Formula ℕ ℕ) :
    tokens (scott χ χs) =
      tokFP ++ (tokens χ ++ tokens (Formula.bigAnd ((List.ofFn χs).map wrap))) := by
  simp only [scott, List.map_ofFn]
  rfl

/-- The tokens from the `y` of the first existential conjunct on, for the quantifier-free part
`c` and the remaining existential conjuncts `cs`. -/
def restTok (c : Formula ℕ ℕ) (cs : List (Formula ℕ ℕ)) : List Token :=
  tokMP ++ (tokens c ++ tokens (Formula.bigAnd (cs.map wrap)))

/-- The core of a piece followed by `∧ ∀x`: the piece without `y ∧ ¬ x = y` in front and
`∧ ∀x` behind. -/
def coreM (p : List Token) : List Token := ((p.drop 6).reverse.drop 3).reverse

/-- The core of the last piece: the piece without `y ∧ ¬ x = y` in front and `⊤` behind. -/
def coreL (p : List Token) : List Token := ((p.drop 6).reverse.drop 1).reverse

/-- The core of the rest of the tokens: of its first piece if there is a further `∃`. -/
def coreOf (s : List Token) : List Token :=
  if s.any isExTok then coreM (beforeSep isExTok s) else coreL s

/-- The test that a list of tokens is the list of tokens of a quantifier-free formula. -/
def qfOK (c : List Token) : Bool :=
  decide (c.foldl (fun acc t => stkStep ⟨true, true, true, true⟩ t acc)
    [some (Obl.form (true, true))] = []) && c.all (fun t => !isQTok t)

/-- The test of a piece followed by a further `∃`. -/
def midOK (s : List Token) : Bool :=
  s.any isExTok && (decide (beforeSep isExTok s = tokMP ++ (coreM (beforeSep isExTok s) ++
    tokMS)) && qfOK (coreM (beforeSep isExTok s)))

/-- The test of the last piece. -/
def lastOK (s : List Token) : Bool :=
  !s.any isExTok && (decide (s = tokMP ++ (coreL s ++ [.verum])) && qfOK (coreL s))

/-- The rest of the tokens after `i` further pieces. -/
def sIt (t : List Token) (i : ℕ) : List Token := (afterSep isExTok)^[i] (tokMP ++ t.drop 5)

/-- The number of `∃` tokens. -/
def numEx (t : List Token) : ℕ := (t.filter isExTok).length

/-- The test that a list of tokens has the shape of the tokens of a sentence in Scott normal
form. -/
def ShapeOK (t : List Token) : Prop :=
  t.take 5 = tokFP ∧ (∀ i < numEx t, midOK (sIt t i) = true) ∧ lastOK (sIt t (numEx t)) = true

/-- A token of an atom is not a quantifier. -/
theorem not_isQTok_atom (α : Atom ℕ ℕ) : ∀ t ∈ atomTokens α, isQTok t = false := by
  have hn : ∀ n, ∀ t ∈ numTokens n, isQTok t = false := by
    intro n t ht
    simp only [numTokens, List.mem_append, List.mem_map, List.mem_singleton] at ht
    rcases ht with ⟨b, -, rfl⟩ | rfl
    · cases b <;> rfl
    · rfl
  have ht : ∀ s : Term ℕ, ∀ t ∈ termTokens s, isQTok t = false := by
    intro s t ht
    rcases s with v | c
    · simp only [termTokens, List.mem_singleton] at ht
      subst ht
      cases v <;> rfl
    · simp only [termTokens, List.mem_cons] at ht
      rcases ht with rfl | ht
      · rfl
      · exact hn c t ht
  intro t h
  rcases α with ⟨s, s'⟩ | ⟨o, s, s'⟩ | ⟨P, ts⟩
  · simp only [atomTokens, List.mem_cons, List.mem_append] at h
    rcases h with rfl | h | h
    · rfl
    · exact ht s t h
    · exact ht s' t h
  · rcases o with i | i <;>
    · simp only [atomTokens, ordTokens, List.mem_cons, List.mem_append] at h
      rcases h with (rfl | h) | h | h
      · rfl
      · exact hn i t h
      · exact ht s t h
      · exact ht s' t h
  · simp only [atomTokens, List.mem_cons, List.mem_append, List.mem_flatMap,
      List.not_mem_nil, or_false] at h
    rcases h with rfl | h | ⟨s, -, h⟩ | rfl
    · rfl
    · exact hn P t h
    · exact ht s t h
    · rfl

/-- A formula is quantifier-free exactly if its tokens hold no quantifier. -/
theorem qf_iff_tokens (φ : Formula ℕ ℕ) :
    φ.QuantifierFree ↔ ∀ t ∈ tokens φ, isQTok t = false := by
  induction φ with
  | verum => simp [Formula.QuantifierFree, tokens, isQTok]
  | atom α => simpa [Formula.QuantifierFree, tokens] using not_isQTok_atom α
  | neg φ ih => simp [Formula.QuantifierFree, tokens, isQTok, ih]
  | and φ ψ ih₁ ih₂ =>
    simp only [Formula.QuantifierFree, tokens, List.mem_cons, List.mem_append, ih₁, ih₂]
    constructor
    · rintro ⟨h₁, h₂⟩ t (rfl | h | h)
      · rfl
      · exact h₁ t h
      · exact h₂ t h
    · intro h
      exact ⟨fun t ht => h t (Or.inr (Or.inl ht)), fun t ht => h t (Or.inr (Or.inr ht))⟩
  | or φ ψ ih₁ ih₂ =>
    simp only [Formula.QuantifierFree, tokens, List.mem_cons, List.mem_append, ih₁, ih₂]
    constructor
    · rintro ⟨h₁, h₂⟩ t (rfl | h | h)
      · rfl
      · exact h₁ t h
      · exact h₂ t h
    · intro h
      exact ⟨fun t ht => h t (Or.inr (Or.inl ht)), fun t ht => h t (Or.inr (Or.inr ht))⟩
  | ex v φ _ => simp [Formula.QuantifierFree, tokens, isQTok]
  | all v φ _ => simp [Formula.QuantifierFree, tokens, isQTok]
  | exGe n v φ _ => simp [Formula.QuantifierFree, tokens, isQTok]

/-- The test for quantifier-free formulas. -/
theorem qfOK_iff (c : List Token) :
    qfOK c = true ↔ ∃ φ : Formula ℕ ℕ, φ.QuantifierFree ∧ tokens φ = c := by
  simp only [qfOK, Bool.and_eq_true, decide_eq_true_eq, foldl_stkStep_eq_nil_iff, List.all_eq_true,
    Bool.not_eq_true']
  constructor
  · rintro ⟨⟨φ, -, rfl⟩, h⟩
    exact ⟨φ, (qf_iff_tokens φ).2 h, rfl⟩
  · rintro ⟨φ, hφ, rfl⟩
    exact ⟨⟨φ, good_all φ, rfl⟩, (qf_iff_tokens φ).1 hφ⟩

/-- A quantifier-free formula has no `∃` token. -/
theorem any_isEx_tokens {φ : Formula ℕ ℕ} (h : φ.QuantifierFree) :
    (tokens φ).any isExTok = false := by
  rw [List.any_eq_false]
  intro t ht
  have := (qf_iff_tokens φ).1 h t ht
  cases t <;> simp_all [isQTok, isExTok]

/-- No token of a quantifier-free formula is `∃`. -/
theorem isEx_false_of_qf {φ : Formula ℕ ℕ} (h : φ.QuantifierFree) :
    ∀ t ∈ tokens φ, isExTok t = false := by
  intro t ht
  have := (qf_iff_tokens φ).1 h t ht
  cases t <;> simp_all [isQTok, isExTok]

/-- The rest of the tokens with no further existential conjunct. -/
theorem restTok_nil (c : Formula ℕ ℕ) :
    restTok c [] = tokMP ++ (tokens c ++ [.verum]) := rfl

/-- The rest of the tokens with a further existential conjunct. -/
theorem restTok_cons (c c' : Formula ℕ ℕ) (cs : List (Formula ℕ ℕ)) :
    restTok c (c' :: cs) = (tokMP ++ (tokens c ++ tokMS)) ++ Token.ex :: restTok c' cs := by
  simp [restTok, Formula.bigAnd, tokens, tokMP, tokMS, wrap, varToken, Formula.eq, atomTokens,
    termTokens, Term.x, Term.y]

/-- The core of a piece followed by `∧ ∀x`. -/
@[simp] theorem coreM_eq (c : List Token) : coreM (tokMP ++ (c ++ tokMS)) = c := by
  simp [coreM, tokMP, tokMS]

/-- The core of the last piece. -/
@[simp] theorem coreL_eq (c : List Token) : coreL (tokMP ++ (c ++ [.verum])) = c := by
  simp [coreL, tokMP]

/-- Pieces of the rest of the tokens of quantifier-free formulas: after `i` further pieces the
rest starts with the `i`-th formula. -/
theorem iterate_restTok (c : Formula ℕ ℕ) (cs : List (Formula ℕ ℕ))
    (hc : c.QuantifierFree) (hcs : ∀ d ∈ cs, d.QuantifierFree) :
    ∀ i, (hi : i < cs.length) →
      (afterSep isExTok)^[i + 1] (restTok c cs) = restTok cs[i] (cs.drop (i + 1)) := by
  induction cs generalizing c with
  | nil => intro i hi; simp at hi
  | cons c' cs ih =>
    have h₀ : afterSep isExTok (restTok c (c' :: cs)) = restTok c' cs := by
      rw [restTok_cons]
      refine afterSep_append_cons _ ?_ rfl
      intro t ht
      simp only [List.mem_append] at ht
      rcases ht with ht | ht | ht
      · simp only [tokMP, List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      · exact isEx_false_of_qf hc t ht
      · simp only [tokMS, List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl <;> rfl
    intro i hi
    rcases i with _ | i
    · simpa using h₀
    · rw [Function.iterate_succ_apply, h₀]
      have := ih c' (hcs c' (by simp)) (fun d hd => hcs d (by simp [hd])) i
        (by simpa using hi)
      simpa using this

/-- The tokens of the rest hold an `∃` exactly if there is a further existential conjunct. -/
theorem any_restTok (c : Formula ℕ ℕ) (cs : List (Formula ℕ ℕ)) (hc : c.QuantifierFree) :
    (restTok c cs).any isExTok = !cs.isEmpty := by
  rcases cs with _ | ⟨c', cs⟩
  · simp [restTok_nil, any_isEx_tokens hc, tokMP, isExTok]
  · simp [restTok_cons, isExTok]

/-- The number of `∃` tokens of the rest. -/
theorem numEx_restTok (c : Formula ℕ ℕ) (cs : List (Formula ℕ ℕ))
    (hc : c.QuantifierFree) (hcs : ∀ d ∈ cs, d.QuantifierFree) :
    numEx (restTok c cs) = cs.length := by
  induction cs generalizing c with
  | nil =>
    have hf : (tokens c).filter isExTok = [] :=
      List.filter_eq_nil_iff.2 (fun t ht => by simp [isEx_false_of_qf hc t ht])
    simp [numEx, restTok_nil, hf, tokMP, isExTok]
  | cons c' cs ih =>
    have hf : (tokens c).filter isExTok = [] :=
      List.filter_eq_nil_iff.2 (fun t ht => by simp [isEx_false_of_qf hc t ht])
    have h := ih c' (hcs c' (by simp)) (fun d hd => hcs d (by simp [hd]))
    simp only [numEx] at h ⊢
    rw [restTok_cons]
    have hA : numEx (tokMP ++ (tokens c ++ tokMS)) = 0 := by
      simp [numEx, hf, tokMP, tokMS, isExTok]
    simp only [numEx] at hA h ⊢
    rw [List.filter_append, List.length_append, hA, List.filter_cons_of_pos rfl,
      List.length_cons, h]
    simp

/-- The test of a piece accepts a piece of quantifier-free formulas. -/
theorem midOK_restTok (c c' : Formula ℕ ℕ) (cs : List (Formula ℕ ℕ))
    (hc : c.QuantifierFree) : midOK (restTok c (c' :: cs)) = true ∧
      coreOf (restTok c (c' :: cs)) = tokens c := by
  have hb : beforeSep isExTok (restTok c (c' :: cs)) = tokMP ++ (tokens c ++ tokMS) := by
    rw [restTok_cons]
    refine beforeSep_append_cons _ ?_ rfl
    intro t ht
    simp only [List.mem_append] at ht
    rcases ht with ht | ht | ht
    · simp only [tokMP, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · exact isEx_false_of_qf hc t ht
    · simp only [tokMS, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl <;> rfl
  have ha := any_restTok c (c' :: cs) hc
  simp only [List.isEmpty_cons, Bool.not_false] at ha
  refine ⟨?_, by simp [coreOf, ha, hb]⟩
  simp only [midOK, ha, hb, coreM_eq, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq,
    true_and]
  exact (qfOK_iff _).2 ⟨c, hc, rfl⟩

/-- The test of the last piece accepts the last piece of a quantifier-free formula. -/
theorem lastOK_restTok (c : Formula ℕ ℕ) (hc : c.QuantifierFree) :
    lastOK (restTok c []) = true ∧ coreOf (restTok c []) = tokens c := by
  have ha := any_restTok c [] hc
  simp only [List.isEmpty_nil, Bool.not_true] at ha
  rw [restTok_nil] at ha ⊢
  refine ⟨?_, by simp [coreOf, ha]⟩
  simp only [lastOK, ha, coreL_eq, Bool.not_false, Bool.true_and, Bool.and_eq_true,
    decide_eq_true_eq, true_and]
  exact (qfOK_iff _).2 ⟨c, hc, rfl⟩

/-- The rest of the tokens of a sentence in Scott normal form. -/
theorem sIt_zero_scott {m : ℕ} (χ : Formula ℕ ℕ) (χs : Fin m → Formula ℕ ℕ) :
    sIt (tokens (scott χ χs)) 0 = restTok χ (List.ofFn χs) := by
  simp [sIt, tokens_scott, restTok, tokFP]

/-- The tokens of a sentence in Scott normal form pass the test of the shape, with the cores
the tokens of its quantifier-free parts. -/
theorem shape_complete {m : ℕ} (χ : Formula ℕ ℕ) (χs : Fin m → Formula ℕ ℕ)
    (hχ : χ.QuantifierFree) (hχs : ∀ i, (χs i).QuantifierFree) :
    numEx (tokens (scott χ χs)) = m ∧ ShapeOK (tokens (scott χ χs)) ∧
      coreOf (sIt (tokens (scott χ χs)) 0) = tokens χ ∧
      ∀ i : Fin m, coreOf (sIt (tokens (scott χ χs)) (i + 1)) = tokens (χs i) := by
  have hcs : ∀ d ∈ List.ofFn χs, d.QuantifierFree := by
    intro d hd
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hd
    exact hχs i
  have hnum : numEx (tokens (scott χ χs)) = m := by
    have h := numEx_restTok χ (List.ofFn χs) hχ hcs
    rw [List.length_ofFn] at h
    have h' : numEx (tokFP ++ (tokens χ ++ tokens (Formula.bigAnd ((List.ofFn χs).map wrap)))) =
        numEx (restTok χ (List.ofFn χs)) := by
      simp [numEx, restTok, tokFP, tokMP, isExTok]
    rw [tokens_scott, h', h]
  -- the rest after `i` pieces
  have hit : ∀ i (hi : i < m), sIt (tokens (scott χ χs)) (i + 1) =
      restTok (χs ⟨i, hi⟩) ((List.ofFn χs).drop (i + 1)) := by
    intro i hi
    have h1 : sIt (tokens (scott χ χs)) (i + 1) =
        (afterSep isExTok)^[i + 1] (sIt (tokens (scott χ χs)) 0) := rfl
    rw [h1, sIt_zero_scott]
    have := iterate_restTok χ (List.ofFn χs) hχ hcs i (by simpa using hi)
    rw [this, List.getElem_ofFn]
  have hpiece : ∀ i ≤ m, ∃ (c : Formula ℕ ℕ) (cs : List (Formula ℕ ℕ)),
      c.QuantifierFree ∧ cs.length = m - i ∧ sIt (tokens (scott χ χs)) i = restTok c cs ∧
        (i = 0 → c = χ) ∧ ∀ (j : ℕ) (hj : j < m), i = j + 1 → c = χs ⟨j, hj⟩ := by
    intro i hi
    rcases i with _ | j
    · exact ⟨χ, List.ofFn χs, hχ, by simp, sIt_zero_scott χ χs, fun _ => rfl,
        fun _ _ h => absurd h (by omega)⟩
    · refine ⟨χs ⟨j, by omega⟩, (List.ofFn χs).drop (j + 1), hχs _, by simp, hit j (by omega),
        fun h => absurd h (by omega), fun j' hj' h => ?_⟩
      have : j = j' := by omega
      subst this
      rfl
  refine ⟨hnum, ⟨?_, fun i hi => ?_, ?_⟩, ?_, fun i => ?_⟩
  · simp [tokens_scott, tokFP]
  · rw [hnum] at hi
    obtain ⟨c, cs, hc, hlen, hs, -, -⟩ := hpiece i hi.le
    rcases cs with _ | ⟨c', cs⟩
    · simp at hlen; omega
    · rw [hs]
      exact (midOK_restTok c c' cs hc).1
  · rw [hnum]
    obtain ⟨c, cs, hc, hlen, hs, -, -⟩ := hpiece m le_rfl
    rw [Nat.sub_self, List.length_eq_zero_iff] at hlen
    subst hlen
    rw [hs]
    exact (lastOK_restTok c hc).1
  · obtain ⟨c, cs, hc, -, hs, h0, -⟩ := hpiece 0 (Nat.zero_le _)
    have e := h0 rfl
    subst e
    rw [hs]
    rcases cs with _ | ⟨c', cs⟩
    · exact (lastOK_restTok _ hc).2
    · exact (midOK_restTok _ c' cs hc).2
  · obtain ⟨c, cs, hc, -, hs, -, hj⟩ := hpiece (i + 1) i.2
    have e := hj i i.2 rfl
    rw [hs, ← e]
    rcases cs with _ | ⟨c', cs⟩
    · exact (lastOK_restTok _ hc).2
    · exact (midOK_restTok _ c' cs hc).2

open Classical in
/-- The formula with a given list of tokens, if there is one. -/
noncomputable def ofTokens (c : List Token) : Formula ℕ ℕ :=
  if h : ∃ φ : Formula ℕ ℕ, φ.QuantifierFree ∧ tokens φ = c then h.choose else .verum

/-- The formula with the tokens accepted by the test for quantifier-free formulas. -/
theorem ofTokens_spec {c : List Token} (h : qfOK c = true) :
    (ofTokens c).QuantifierFree ∧ tokens (ofTokens c) = c := by
  have h' := (qfOK_iff c).1 h
  rw [ofTokens, dif_pos h']
  exact h'.choose_spec

/-- Pieces that pass the tests are the rest of the tokens of the formulas of their cores. -/
theorem restTok_of_checks : ∀ (n : ℕ) (s : List Token),
    (∀ i < n, midOK ((afterSep isExTok)^[i] s) = true) →
      lastOK ((afterSep isExTok)^[n] s) = true →
      s = restTok (ofTokens (coreOf s))
        (List.ofFn fun i : Fin n => ofTokens (coreOf ((afterSep isExTok)^[i.val + 1] s))) := by
  intro n
  induction n with
  | zero =>
    intro s _ hl
    simp only [Function.iterate_zero, id] at hl
    simp only [lastOK, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hl
    obtain ⟨ha, hs, hq⟩ := hl
    have := ofTokens_spec hq
    rw [List.ofFn_zero, restTok_nil, coreOf, ha]
    simp only [Bool.false_eq_true, if_false, this.2]
    exact hs
  | succ n ih =>
    intro s hm hl
    have h0 := hm 0 (Nat.succ_pos _)
    simp only [Function.iterate_zero, id] at h0
    have h0' := h0
    simp only [midOK, Bool.and_eq_true, decide_eq_true_eq] at h0'
    obtain ⟨ha, hb, hq⟩ := h0'
    have hs' := ih (afterSep isExTok s)
      (fun i hi => by
        have := hm (i + 1) (by omega)
        rwa [Function.iterate_succ_apply] at this)
      (by rwa [Function.iterate_succ_apply] at hl)
    obtain ⟨e, he, hsplit⟩ := beforeSep_append_afterSep isExTok s ha
    have he' : e = .ex := by cases e <;> first | rfl | simp [isExTok] at he
    subst he'
    rw [List.ofFn_succ]
    simp only [Fin.val_zero, Fin.val_succ, zero_add, Function.iterate_one]
    rw [restTok_cons]
    have hc := ofTokens_spec hq
    have hcore : coreOf s = coreM (beforeSep isExTok s) := by simp [coreOf, ha]
    rw [hcore, hc.2]
    have hs'' : afterSep isExTok s = restTok (ofTokens (coreOf (afterSep isExTok s)))
        (List.ofFn fun i : Fin n =>
          ofTokens (coreOf ((afterSep isExTok)^[i.val + 1 + 1] s))) := by
      refine hs'.trans ?_
      simp only [Function.iterate_succ_apply]
    rw [← hs'', ← hb]
    exact hsplit

/-- Tokens that pass the test of the shape are the tokens of a sentence in Scott normal form
whose parts are quantifier-free, with the cores as their tokens. -/
theorem shape_sound {t : List Token} (h : ShapeOK t) :
    ∃ (χ : Formula ℕ ℕ) (χs : Fin (numEx t) → Formula ℕ ℕ),
      χ.QuantifierFree ∧ (∀ i, (χs i).QuantifierFree) ∧ t = tokens (scott χ χs) ∧
      coreOf (sIt t 0) = tokens χ ∧
        ∀ i : Fin (numEx t), coreOf (sIt t (i + 1)) = tokens (χs i) := by
  obtain ⟨hfp, hm, hl⟩ := h
  have hr := restTok_of_checks (numEx t) (sIt t 0) (fun i hi => by simpa [sIt] using hm i hi)
    (by simpa [sIt] using hl)
  -- the cores
  have hq0 : qfOK (coreOf (sIt t 0)) = true := by
    rcases Nat.eq_zero_or_pos (numEx t) with h0 | h0
    · have := hl
      rw [h0] at this
      simp only [lastOK, Bool.and_eq_true, Bool.not_eq_true'] at this
      simp [coreOf, this.1, this.2.2]
    · have := hm 0 h0
      simp only [midOK, Bool.and_eq_true] at this
      simp [coreOf, this.1, this.2.2]
  have hqi : ∀ i : Fin (numEx t), qfOK (coreOf (sIt t (i + 1))) = true := by
    intro i
    rcases Nat.lt_or_ge (i.val + 1) (numEx t) with h1 | h1
    · have := hm (i + 1) h1
      simp only [midOK, Bool.and_eq_true] at this
      simp [coreOf, this.1, this.2.2]
    · have h2 : i.val + 1 = numEx t := by omega
      have := hl
      rw [← h2] at this
      simp only [lastOK, Bool.and_eq_true, Bool.not_eq_true'] at this
      simp [coreOf, this.1, this.2.2]
  refine ⟨ofTokens (coreOf (sIt t 0)), fun i => ofTokens (coreOf (sIt t (i + 1))),
    (ofTokens_spec hq0).1, fun i => (ofTokens_spec (hqi i)).1, ?_, (ofTokens_spec hq0).2.symm,
    fun i => (ofTokens_spec (hqi i)).2.symm⟩
  have hr' : tokMP ++ t.drop 5 = restTok (ofTokens (coreOf (sIt t 0)))
      (List.ofFn fun i : Fin (numEx t) => ofTokens (coreOf (sIt t (i + 1)))) := hr
  have hd := List.append_cancel_left hr'
  have ht : t = tokFP ++ t.drop 5 := by rw [← hfp, List.take_append_drop]
  rw [tokens_scott]
  exact ht.trans (by rw [hd])

/-! ### The shape tests as functions of words -/

/-- The rest after `i` pieces of the tokens written by `u`, for the argument `pair (1^i) u`,
as a word. -/
def sW (w : Word) : Word :=
  (sIt (dec (pairSnd w)) (pairFst w).length).flatMap Token.bits

/-- The rest after a number of pieces is computable in polynomial time. -/
theorem polyTime_sW : PolyTime sW := by
  have hinit : PolyTime (fun w : Word => tokMP ++ (dec (pairSnd w)).drop 5) :=
    polyTime_const_append _ (polyTime_comp
      (polyTime_of_eq (polyTime_comp polyTime_pairSnd pt_dec) fun _ => rfl) (polyTime_drop 5))
  obtain ⟨q, hq⟩ := polyTime_length_le hinit
  have hit := polyTime_iterate_from (polyTime_afterSep isExTok) polyTime_pairFst hinit (q := q)
    (fun w i hi => by
      clear hi
      refine le_trans ?_ (hq w)
      induction i with
      | zero => exact le_rfl
      | succ i ih =>
        rw [Function.iterate_succ_apply']
        exact (length_afterSep_le _ _).trans ih)
  exact polyTime_flatMap_comp hit Token.bits

/-- The test of a piece on words. -/
def midW (s : Word) : Word := [midOK (dec s)]

/-- The test of the last piece on words. -/
def lastW (s : Word) : Word := [lastOK (dec s)]

/-- The core of the rest, as a word. -/
def coreW (s : Word) : Word := (coreOf (dec s)).flatMap Token.bits

/-- The test of the first five tokens on words. -/
def fpW (u : Word) : Word := [decide ((dec u).take 5 = tokFP)]

/-- The number of `∃` tokens written by a word, in unary. -/
def numExW (u : Word) : Word := ((dec u).filter isExTok).map (fun _ => true)

/-- The test of quantifier-free formulas is computable in polynomial time. -/
theorem polyTime_qfOK : PolyTime (fun c : List Token => [qfOK c]) :=
  SpaceBridge.polyTime_test_and
    (polyTime_decide_eq (polyTime_foldl_stkStep _ _) (polyTime_const [])) (polyTime_all _)

/-- The core of a piece followed by `∧ ∀x` is computable in polynomial time. -/
theorem polyTime_coreM : PolyTime coreM :=
  polyTime_comp (polyTime_comp (polyTime_comp (polyTime_drop 6) polyTime_reverse)
    (polyTime_drop 3)) polyTime_reverse

/-- The core of the last piece is computable in polynomial time. -/
theorem polyTime_coreL : PolyTime coreL :=
  polyTime_comp (polyTime_comp (polyTime_comp (polyTime_drop 6) polyTime_reverse)
    (polyTime_drop 1)) polyTime_reverse

/-- The test of a piece is computable in polynomial time. -/
theorem polyTime_midW : PolyTime midW := by
  have hb := polyTime_beforeSep (Γ := Token) isExTok
  have hc := polyTime_comp hb polyTime_coreM
  have h : PolyTime (fun s : List Token => [midOK s]) :=
    SpaceBridge.polyTime_test_and (polyTime_any _)
      (SpaceBridge.polyTime_test_and
        (polyTime_decide_eq hb (polyTime_const_append _ (polyTime_append_const hc _)))
        (polyTime_comp hc polyTime_qfOK))
  exact polyTime_comp pt_dec h

/-- The test of the last piece is computable in polynomial time. -/
theorem polyTime_lastW : PolyTime lastW := by
  have h : PolyTime (fun s : List Token => [lastOK s]) :=
    SpaceBridge.polyTime_test_and (SpaceBridge.polyTime_test_not (polyTime_any _))
      (SpaceBridge.polyTime_test_and
        (polyTime_decide_eq polyTime_id
          (polyTime_const_append _ (polyTime_append_const polyTime_coreL _)))
        (polyTime_comp polyTime_coreL polyTime_qfOK))
  exact polyTime_comp pt_dec h

/-- The core of the rest is computable in polynomial time. -/
theorem polyTime_coreW : PolyTime coreW := by
  have h : PolyTime coreOf :=
    polyTime_of_eq (polyTime_cond (polyTime_any isExTok)
      (polyTime_comp (polyTime_beforeSep isExTok) polyTime_coreM) polyTime_coreL)
      fun s => by unfold coreOf; cases s.any isExTok <;> rfl
  exact polyTime_flatMap_comp (polyTime_comp pt_dec h) Token.bits

/-- The test of the first five tokens is computable in polynomial time. -/
theorem polyTime_fpW : PolyTime fpW :=
  polyTime_decide_eq (polyTime_comp pt_dec (polyTime_take 5)) (polyTime_const _)

/-- The number of `∃` tokens is computable in polynomial time. -/
theorem polyTime_numExW : PolyTime numExW :=
  polyTime_comp (polyTime_comp pt_dec (polyTime_filter _)) (polyTime_map _)

-- This namespace and the local instance stay open until `end Step3`.
open Lax238815Proofs.TokenReading

attribute [local instance] varFintype

/-! ### Reading the tokens of a formula from right to left -/

/-- The output after a token: unchanged after a kept token, and otherwise the value of the
expression of the token on the kept tokens, the context `z` and the output so far. -/
def outStep (g : Token → Ex) (t : Token) (buf : List Token) (z out : Word) : Word :=
  if isBufTok t then out else ev (g t) (enc [buf.flatMap Token.bits, z, out])

/-- One step of the reading: the kept tokens as letters of the first kind, the output as
letters of the second kind. -/
def gStep (g : Token → Ex) (t : Token) (z : Word) (acc : List (Token ⊕ Bool)) :
    List (Token ⊕ Bool) :=
  (stepBuf t (lefts acc)).map Sum.inl ++ (outStep g t (lefts acc) z (rights acc)).map Sum.inr

/-- The output after reading the tokens written by the first word from right to left, with
the second word as context. -/
def runW (g : Token → Ex) (w : Word) : Word :=
  rights ((dec (pairFst w)).reverse.foldl (fun acc t => gStep g t (pairSnd w) acc) [])

/-- The value of the reading on a formula: an expression of a token is applied at every
token that is not kept. -/
def Gv (g : Token → Ex) (z : Word) : Formula ℕ ℕ → Word → Word
  | .verum, o => outStep g .verum [] z o
  | .atom α, o => outStep g (atomHead α) (atomTail α) z o
  | .neg φ, o => outStep g .neg [] z (Gv g z φ o)
  | .and φ ψ, o => outStep g .and [] z (Gv g z φ (Gv g z ψ o))
  | .or φ ψ, o => outStep g .or [] z (Gv g z φ (Gv g z ψ o))
  | .ex v φ, o => outStep g .ex [varToken v] z (Gv g z φ o)
  | .all v φ, o => outStep g .all [varToken v] z (Gv g z φ o)
  | .exGe _ _ _, o => o

/-- The terms of all atoms of a formula are variables. -/
def VarTerms (φ : Formula ℕ ℕ) : Prop := ∀ α ∈ φ.atoms, ∀ t ∈ α.terms, ∃ v, t = Term.var v

/-- Kept tokens are pushed onto the kept tokens and leave the output alone. -/
theorem foldl_push (g : Token → Ex) (z : Word) (l buf : List Token) (o : Word)
    (hl : ∀ t ∈ l, isBufTok t = true) :
    l.reverse.foldl (fun acc t => gStep g t z acc) (buf.map Sum.inl ++ o.map Sum.inr) =
      (l ++ buf).map Sum.inl ++ o.map Sum.inr := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    rw [List.reverse_cons, List.foldl_append, ih fun u hu => hl u (List.mem_cons_of_mem _ hu)]
    have ht := hl t List.mem_cons_self
    simp only [List.foldl_cons, List.foldl_nil, gStep, lefts_append, lefts_map_inl,
      lefts_map_inr, List.append_nil, rights_append, rights_map_inl, rights_map_inr,
      List.nil_append, outStep, ht, if_true]
    cases t <;> simp_all [isBufTok, stepBuf]

/-- Reading the tokens of a formula without counting quantifiers whose terms are variables
gives the value of the reading on the formula. -/
theorem fold_Gv (g : Token → Ex) (z : Word) (φ : Formula ℕ ℕ) (hc : φ.CountingFree)
    (hv : VarTerms φ) (o : Word) :
    (tokens φ).reverse.foldl (fun acc t => gStep g t z acc) (o.map Sum.inr) =
      (Gv g z φ o).map Sum.inr := by
  have hst : ∀ l : Word, l.map (Sum.inr : Bool → Token ⊕ Bool) =
      ([] : List Token).map Sum.inl ++ l.map Sum.inr := fun l => rfl
  induction φ generalizing o with
  | verum => simp [tokens, gStep, Gv, stepBuf, outStep, isBufTok]
  | atom α =>
    rw [tokens, atomTokens_eq, List.reverse_cons, List.foldl_append, hst,
      foldl_push g z _ [] o (isBufTok_atomTail α (hv α (by simp [Formula.atoms])))]
    have hB : stepBuf (atomHead α) (atomTail α ++ []) = [] := by
      rcases α with _ | ⟨_ | _, _, _⟩ | _ <;> rfl
    simp only [List.foldl_cons, List.foldl_nil, gStep, lefts_append, lefts_map_inl,
      lefts_map_inr, rights_append, rights_map_inl, rights_map_inr, List.nil_append,
      List.append_nil, Gv]
    rw [List.append_nil] at hB
    rw [hB, List.map_nil, List.nil_append]
  | neg φ ih =>
    rw [tokens, List.reverse_cons, List.foldl_append, ih hc hv]
    simp [gStep, Gv, stepBuf, outStep, isBufTok]
  | and φ ψ ih₁ ih₂ =>
    rw [tokens, List.reverse_cons, List.reverse_append, List.foldl_append, List.foldl_append,
      ih₂ hc.2 (fun α hα => hv α (Or.inr hα)), ih₁ hc.1 (fun α hα => hv α (Or.inl hα))]
    simp [gStep, Gv, stepBuf, outStep, isBufTok]
  | or φ ψ ih₁ ih₂ =>
    rw [tokens, List.reverse_cons, List.reverse_append, List.foldl_append, List.foldl_append,
      ih₂ hc.2 (fun α hα => hv α (Or.inr hα)), ih₁ hc.1 (fun α hα => hv α (Or.inl hα))]
    simp [gStep, Gv, stepBuf, outStep, isBufTok]
  | ex v φ ih =>
    rw [tokens, List.reverse_cons, List.reverse_cons, List.foldl_append, List.foldl_append,
      ih hc hv]
    cases v <;> simp [gStep, Gv, stepBuf, outStep, isBufTok, varToken]
  | all v φ ih =>
    rw [tokens, List.reverse_cons, List.reverse_cons, List.foldl_append, List.foldl_append,
      ih hc hv]
    cases v <;> simp [gStep, Gv, stepBuf, outStep, isBufTok, varToken]
  | exGe _ _ _ _ => exact absurd hc id

/-- The output of the reading of the tokens of a formula. -/
theorem runW_eq (g : Token → Ex) (φ : Formula ℕ ℕ) (hc : φ.CountingFree) (hv : VarTerms φ)
    (z : Word) : runW g (pair (code φ) z) = Gv g z φ [] := by
  have h := fold_Gv g z φ hc hv []
  simp only [List.map_nil] at h
  rw [runW, pairFst_pair, pairSnd_pair, dec_code, h, rights_map_inr]

/-- The reading is computable in polynomial time if the expressions add a bounded number of
letters for every letter of the context. -/
theorem polyTime_runW (g : Token → Ex) (d : ℕ)
    (hg : ∀ t b z o, (ev (g t) (enc [b, z, o])).length ≤ o.length + d * (z.length + 1)) :
    PolyTime (runW g) := by
  have hl : PolyTime (lefts : List (Bool ⊕ (Token ⊕ Bool)) → List Bool) := polyTime_filterMap _
  have hr : PolyTime (rights : List (Bool ⊕ (Token ⊕ Bool)) → List (Token ⊕ Bool)) :=
    polyTime_filterMap _
  have hrl : PolyTime (fun u : List (Bool ⊕ (Token ⊕ Bool)) => lefts (rights u)) :=
    polyTime_comp hr (polyTime_filterMap _)
  have hrr : PolyTime (fun u : List (Bool ⊕ (Token ⊕ Bool)) => rights (rights u)) :=
    polyTime_comp hr (polyTime_filterMap _)
  have henc : PolyTime (fun u : List (Bool ⊕ (Token ⊕ Bool)) =>
      enc [(lefts (rights u)).flatMap Token.bits, lefts u, rights (rights u)]) := by
    refine polyTime_of_eq (polyTime_append
      (polyTime_append_const (polyTime_comp (polyTime_flatMap_comp hrl Token.bits)
        (polyTime_map some)) [none])
      (polyTime_append (polyTime_append_const (polyTime_comp hl (polyTime_map some)) [none])
        (polyTime_append_const (polyTime_comp hrr (polyTime_map some)) [none])))
      fun u => ?_
    simp [enc]
  have hstep : ∀ t : Token, PolyTime (fun u : List (Bool ⊕ (Token ⊕ Bool)) =>
      gStep g t (lefts u) (rights u)) := by
    intro t
    have hbuf : PolyTime (fun u : List (Bool ⊕ (Token ⊕ Bool)) =>
        stepBuf t (lefts (rights u))) := by
      cases t
      all_goals first
        | exact polyTime_cons _ hrl
        | exact polyTime_const []
        | exact hrl
    have hout : PolyTime (fun u : List (Bool ⊕ (Token ⊕ Bool)) =>
        outStep g t (lefts (rights u)) (lefts u) (rights (rights u))) := by
      unfold outStep
      cases isBufTok t
      · exact polyTime_comp henc (polyTime_ev (g t))
      · exact hrr
    exact polyTime_append (polyTime_comp hbuf (polyTime_map _))
      (polyTime_comp hout (polyTime_map _))
  have hctr : PolyTime (fun w : Word => (dec (pairFst w)).reverse) :=
    polyTime_comp (polyTime_comp polyTime_pairFst pt_dec) polyTime_reverse
  obtain ⟨pc, hpc⟩ := polyTime_length_le hctr
  obtain ⟨pz, hpz⟩ := polyTime_length_le polyTime_pairSnd
  have hfold := polyTime_foldl_param (step := fun t z acc => gStep g t z acc) hstep hctr
    polyTime_pairSnd (polyTime_const []) (q := pc * (1 + Polynomial.C d * (pz + 1)))
    (fun w k hk => by
      have hs : ∀ (a : Token) (x : List (Token ⊕ Bool)),
          (gStep g a (pairSnd w) x).length ≤ x.length + (1 + d * ((pairSnd w).length + 1)) := by
        intro a x
        have h₁ := length_lefts_add_rights x
        have h₂ : (stepBuf a (lefts x)).length ≤ (lefts x).length + 1 := by
          cases a <;> simp [stepBuf]
        have h₃ : (outStep g a (lefts x) (pairSnd w) (rights x)).length ≤
            (rights x).length + d * ((pairSnd w).length + 1) := by
          unfold outStep
          split
          · omega
          · exact hg _ _ _ _
        simp only [gStep, List.length_append, List.length_map]
        omega
      have h := length_foldl_le_add_mul hs (((dec (pairFst w)).reverse).take k) []
      have h₄ : (((dec (pairFst w)).reverse).take k).length ≤ pc.eval w.length := by
        rw [List.length_take]
        exact (Nat.min_le_left _ _).trans (hk.trans (hpc w))
      have h₅ := hpz w
      simp only [List.length_nil, zero_add] at h
      simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_one,
        Polynomial.eval_C]
      refine h.trans (Nat.mul_le_mul h₄ ?_)
      have : d * ((pairSnd w).length + 1) ≤ d * (pz.eval w.length + 1) :=
        Nat.mul_le_mul_left _ (by omega)
      omega)
  exact polyTime_comp hfold (polyTime_filterMap _)

/-! ### The variables and the digits of the kept tokens -/

/-- The number of variables among the kept tokens, in unary. -/
def nvarsW (w : Word) : Word := (varsOf (dec w)).map fun _ => true

/-- Whether the first variable among the kept tokens is `y`. -/
def isY1W (w : Word) : Word := [decide ((varsOf (dec w)).head? = some .y)]

/-- Whether the second variable among the kept tokens is `y`. -/
def isY2W (w : Word) : Word := [decide ((varsOf (dec w)).tail.head? = some .y)]

/-- Whether the number among the kept tokens is one. -/
def isOneW (w : Word) : Word := [decide (digitsOf (dec w) = [true])]

/-- The digits of the number among the kept tokens, each after a one. -/
def digPairsW (w : Word) : Word := (digitsOf (dec w)).flatMap fun d => [true, d]

/-- The variables among the tokens written by a word are computable in polynomial time. -/
theorem polyTime_varsOfW : PolyTime (fun w : Word => varsOf (dec w)) :=
  polyTime_comp pt_dec (polyTime_filterMap tokVar)

/-- The digits among the tokens written by a word are computable in polynomial time. -/
theorem polyTime_digitsOfW : PolyTime (fun w : Word => digitsOf (dec w)) :=
  polyTime_comp (polyTime_comp pt_dec (polyTime_takeWhile _)) (polyTime_map _)

/-- The number of variables is computable in polynomial time. -/
theorem polyTime_nvarsW : PolyTime nvarsW :=
  polyTime_comp polyTime_varsOfW (polyTime_map _)

/-- The test of the first variable is computable in polynomial time. -/
theorem polyTime_isY1W : PolyTime isY1W :=
  polyTime_of_eq (polyTime_comp polyTime_varsOfW
    (polyTime_headTest fun o : Option Var => decide (o = some Var.y))) fun _ => rfl

/-- The test of the second variable is computable in polynomial time. -/
theorem polyTime_isY2W : PolyTime isY2W :=
  polyTime_of_eq (polyTime_comp (polyTime_comp polyTime_varsOfW polyTime_tail)
    (polyTime_headTest fun o : Option Var => decide (o = some Var.y))) fun _ => rfl

/-- The test of the number one is computable in polynomial time. -/
theorem polyTime_isOneW : PolyTime isOneW :=
  polyTime_decide_eq polyTime_digitsOfW (polyTime_const _)

/-- The digits, each after a one, are computable in polynomial time. -/
theorem polyTime_digPairsW : PolyTime digPairsW :=
  polyTime_flatMap_comp polyTime_digitsOfW _

/-! ### Evaluating a quantifier-free formula at a pair -/

/-- The expressions of the evaluation, for the conditions `cE` of the atoms: a stack of truth
values, with `⊤`, `¬`, `∧`, `∨` acting on its top. -/
def evG (cE : Token → Ex) : Token → Ex
  | .verum => .cat tt (.var 2)
  | .neg => .cat (bnot (.take (.var 2) (num 1))) (.drop (.var 2) (num 1))
  | .and => .cat (band (.take (.var 2) (num 1)) (.take (.drop (.var 2) (num 1)) (num 1)))
      (.drop (.var 2) (num 2))
  | .or => .cat (bor (.take (.var 2) (num 1)) (.take (.drop (.var 2) (num 1)) (num 1)))
      (.drop (.var 2) (num 2))
  | .eq => .cat (.ite (cE .eq) tt ff) (.var 2)
  | .le => .cat (.ite (cE .le) tt ff) (.var 2)
  | .succ => .cat (.ite (cE .succ) tt ff) (.var 2)
  | .rel => .cat (.ite (cE .rel) tt ff) (.var 2)
  | _ => .var 2

/-- A step of the evaluation adds at most one truth value. -/
theorem length_evG (cE : Token → Ex) (t : Token) (b z o : Word) :
    (ev (evG cE t) (enc [b, z, o])).length ≤ o.length + 1 * (z.length + 1) := by
  cases t <;> simp only [evG, ev_cat, List.length_append, bnot, band, bor, ev_ite, ev_var,
    ev_take, ev_drop, nv_num, tt, ff, ev_lit] <;> (try split_ifs) <;> simp <;> omega

/-- The value of the expression of an atom: its condition, pushed onto the stack. -/
theorem ev_atomE (c : Ex) (b z o : Word) :
    ev (.cat (.ite c tt ff) (.var 2)) (enc [b, z, o]) = decide (Tr c (enc [b, z, o])) :: o := by
  simp only [ev_cat, ev_ite, ev_var]
  by_cases h : Tr c (enc [b, z, o])
  · have h' : ev c (enc [b, z, o]) = [true] := h
    simp [h', h, tt]
  · have h' : ¬ ev c (enc [b, z, o]) = [true] := h
    simp [h', h, ff]

open Classical in
/-- The evaluation of a quantifier-free formula pushes its truth value, provided that the
conditions of its atoms are their truth. -/
theorem Gv_evG {A : Type} (𝔄 : Struct ℕ ℕ A) (g : Var → A) (cE : Token → Ex) (z : Word)
    (φ : Formula ℕ ℕ) (hφ : φ.QuantifierFree)
    (hat : ∀ α ∈ φ.atoms, ∀ o : Word,
      Tr (cE (atomHead α)) (enc [(atomTail α).flatMap Token.bits, z, o]) ↔ 𝔄.HoldsAtom g α)
    (o : Word) :
    Gv (evG cE) z φ o = decide (𝔄.Sat g φ) :: o := by
  induction φ generalizing o with
  | verum =>
    have h : 𝔄.Sat g .verum := trivial
    simp [Gv, outStep, isBufTok, evG, tt, ev_cat, h]
  | atom α =>
    have h := hat α (by simp [Formula.atoms]) o
    have hh : evG cE (atomHead α) = .cat (.ite (cE (atomHead α)) tt ff) (.var 2) := by
      rcases α with _ | ⟨_ | _, _, _⟩ | _ <;> rfl
    have hb : isBufTok (atomHead α) = false := by
      rcases α with _ | ⟨_ | _, _, _⟩ | _ <;> rfl
    simp only [Gv, outStep, hb, hh, ev_atomE, Bool.false_eq_true, if_false, Struct.Sat]
    simp only [List.cons.injEq, and_true]
    exact decide_eq_decide.2 h
  | neg φ ih =>
    rw [Gv, ih hφ hat]
    simp only [outStep, isBufTok, evG, bnot, Bool.false_eq_true, if_false, ev_cat, ev_ite,
      ev_take, ev_drop, ev_var, nv_num, Struct.Sat]
    by_cases hs : 𝔄.Sat g φ <;> simp [hs, tt, ff]
  | and φ ψ ih₁ ih₂ =>
    rw [Gv, ih₂ hφ.2 (fun α hα => hat α (Or.inr hα)), ih₁ hφ.1 (fun α hα => hat α (Or.inl hα))]
    simp only [outStep, isBufTok, evG, band, Bool.false_eq_true, if_false, ev_cat, ev_ite,
      ev_take, ev_drop, ev_var, nv_num, Struct.Sat]
    by_cases h₁ : 𝔄.Sat g φ <;> by_cases h₂ : 𝔄.Sat g ψ <;> simp [h₁, h₂, ff]
  | or φ ψ ih₁ ih₂ =>
    rw [Gv, ih₂ hφ.2 (fun α hα => hat α (Or.inr hα)), ih₁ hφ.1 (fun α hα => hat α (Or.inl hα))]
    simp only [outStep, isBufTok, evG, bor, Bool.false_eq_true, if_false, ev_cat, ev_ite,
      ev_take, ev_drop, ev_var, nv_num, Struct.Sat]
    by_cases h₁ : 𝔄.Sat g φ <;> by_cases h₂ : 𝔄.Sat g ψ <;> simp [h₁, h₂, tt]
  | ex v φ _ => exact absurd hφ id
  | all v φ _ => exact absurd hφ id
  | exGe _ _ _ _ => exact absurd hφ id

/-! ### The keys of the occurrences of predicates -/

/-- The occurrences of predicates in a formula, from left to right: the name and the number
of terms. -/
def occList : Formula ℕ ℕ → List (ℕ × ℕ)
  | .verum => []
  | .atom (.rel P ts) => [(P, ts.length)]
  | .atom _ => []
  | .neg φ => occList φ
  | .and φ ψ => occList φ ++ occList ψ
  | .or φ ψ => occList φ ++ occList ψ
  | .ex _ φ => occList φ
  | .all _ φ => occList φ
  | .exGe _ _ φ => occList φ

/-- The key of an occurrence: whether it has two terms, then the key of the name. -/
def kwM (L : ℕ) (p : ℕ × ℕ) : Word := decide (p.2 = 2) :: padKey L (Nat.bits p.1)

/-- The expression of the key of the atom whose tail is kept, with the length of the context
as the bound `L`. -/
def keyE : Ex :=
  .cat (beqn (.app nvarsW polyTime_nvarsW (.var 0)) (num 2))
    (.take (.cat (.app digPairsW polyTime_digPairsW (.var 0))
      (.loop (.var 1) (.lit [false, false])))
      (.cat (.var 1) (.var 1)))

/-- The expressions of the reading of the keys: at a predicate, its key is written. -/
def gK : Token → Ex
  | .rel => .cat keyE (.var 2)
  | _ => .var 2

/-- The value of the test that two numbers are equal. -/
theorem ev_beqn (a b : Ex) (u : List Lt) : ev (beqn a b) u = [decide (nv a u = nv b u)] := by
  have e : ev (beqn a b) u = if [decide ((ev a u).length ≤ (ev b u).length)] = [true] then
      [decide ((ev b u).length ≤ (ev a u).length)] else [false] := rfl
  rw [e, nv, nv]
  by_cases h₁ : (ev a u).length ≤ (ev b u).length
  · by_cases h₂ : (ev b u).length ≤ (ev a u).length
    · simp [Nat.le_antisymm h₁ h₂]
    · simp [h₁, h₂]; omega
  · simp [h₁]; omega

/-- Pairs of zeros, as often as a number. -/
theorem flatMap_range_zeros (n : ℕ) :
    (List.range n).flatMap (fun _ => [false, false]) = List.replicate (2 * n) false := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, ih, show 2 * (n + 1) = 2 * n + 2 by ring,
      List.replicate_add]
    rfl

/-- The key of an atom whose terms are variables. -/
theorem ev_keyE (P : ℕ) (ts : List (Term ℕ)) (h : ∀ t ∈ ts, ∃ v, t = Term.var v) (z o : Word) :
    ev keyE (enc [(atomTail (.rel P ts)).flatMap Token.bits, z, o]) =
      kwM z.length (P, ts.length) := by
  obtain ⟨vs, rfl⟩ := terms_vars ts h
  have hv : varsOf (atomTail (.rel P (vs.map Term.var))) = vs := by
    rw [atomTail, varsOf_numTokens]
    simp only [varsOf, List.filterMap_append] at *
    have := varsOf_vars vs
    simp only [varsOf] at this
    simp [this, tokVar]
  have hd : digitsOf (atomTail (.rel P (vs.map Term.var))) = Nat.bits P := by
    rw [atomTail, digitsOf_numTokens]
  simp only [keyE, ev_cat, ev_beqn, ev_take, ev_app, ev_var, ev_loop, ev_lit, nv,
    nvarsW, digPairsW, flatMap_range_zeros]
  simp [kwM, padKey, List.length_map, two_mul, hv, hd, num, dec_bits]

/-- The reading of the keys of a formula whose terms are variables writes the keys of its
occurrences of predicates. -/
theorem Gv_gK (z : Word) (φ : Formula ℕ ℕ) (hc : φ.CountingFree) (hv : VarTerms φ)
    (o : Word) :
    Gv gK z φ o = (occList φ).flatMap (kwM z.length) ++ o := by
  induction φ generalizing o with
  | verum => simp [Gv, outStep, isBufTok, gK, occList]
  | atom α =>
    rcases α with ⟨s, t⟩ | ⟨_ | _, s, t⟩ | ⟨P, ts⟩
    · simp [Gv, outStep, isBufTok, gK, occList, atomHead]
    · simp [Gv, outStep, isBufTok, gK, occList, atomHead]
    · simp [Gv, outStep, isBufTok, gK, occList, atomHead]
    · have h := ev_keyE P ts (by simpa [Atom.terms] using hv (.rel P ts) (by simp [Formula.atoms]))
        z o
      simp only [Gv, outStep, atomHead, isBufTok, gK, Bool.false_eq_true, if_false, ev_cat,
        h, ev_var, occList]
      simp
  | neg φ ih =>
    simp [Gv, outStep, isBufTok, gK, occList, ih hc hv]
  | and φ ψ ih₁ ih₂ =>
    simp [Gv, outStep, isBufTok, gK, occList, ih₁ hc.1 (fun α hα => hv α (Or.inl hα)),
      ih₂ hc.2 (fun α hα => hv α (Or.inr hα))]
  | or φ ψ ih₁ ih₂ =>
    simp [Gv, outStep, isBufTok, gK, occList, ih₁ hc.1 (fun α hα => hv α (Or.inl hα)),
      ih₂ hc.2 (fun α hα => hv α (Or.inr hα))]
  | ex v φ ih => simp [Gv, outStep, isBufTok, gK, occList, ih hc hv]
  | all v φ ih => simp [Gv, outStep, isBufTok, gK, occList, ih hc hv]
  | exGe _ _ _ _ => exact absurd hc id

/-- A step of the reading of the keys adds at most two letters per letter of the context. -/
theorem length_gK (t : Token) (b z o : Word) :
    (ev (gK t) (enc [b, z, o])).length ≤ o.length + 2 * (z.length + 1) := by
  cases t <;> simp [gK, keyE, ev_beqn, nv]
  all_goals omega

/-- The keys of the occurrences of predicates of the formula with code `u`, written with the
bound `|u|`. -/
def ksW (u : Word) : Word := runW gK (pair u u)

/-- The keys are computable in polynomial time. -/
theorem polyTime_ksW : PolyTime ksW :=
  polyTime_comp (polyTime_pair polyTime_id polyTime_id) (polyTime_runW gK 2 length_gK)

/-- The keys of a formula without counting quantifiers whose terms are variables. -/
theorem ksW_code (φ : Formula ℕ ℕ) (hc : φ.CountingFree) (hv : VarTerms φ) :
    ksW (code φ) = (occList φ).flatMap (kwM (code φ).length) := by
  rw [ksW, runW_eq gK φ hc hv, Gv_gK _ φ hc hv, List.append_nil]

/-! ### Facts on the occurrences -/

/-- The occurrences are the predicates with their arities. -/
theorem mem_occList {φ : Formula ℕ ℕ} {p : ℕ × ℕ} : p ∈ occList φ ↔ p ∈ φ.preds := by
  rcases p with ⟨P, n⟩
  simp only [Formula.preds, Set.mem_ofPred_eq]
  induction φ with
  | verum => simp [occList, Formula.atoms]
  | atom a =>
    rcases a with _ | _ | ⟨Q, ts⟩
    · simp [occList, Formula.atoms]
    · simp [occList, Formula.atoms]
    · simp only [occList, Formula.atoms, List.mem_singleton, Set.mem_singleton_iff,
        Prod.mk.injEq, Atom.rel.injEq]
      constructor
      · rintro ⟨rfl, rfl⟩; exact ⟨ts, ⟨rfl, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨rfl, rfl⟩, rfl⟩; exact ⟨rfl, rfl⟩
  | neg φ ih => simpa [occList, Formula.atoms] using ih
  | and φ ψ ih₁ ih₂ =>
    simp only [occList, List.mem_append, ih₁, ih₂, Formula.atoms, Set.mem_union]
    constructor
    · rintro (⟨ts, h, h'⟩ | ⟨ts, h, h'⟩)
      · exact ⟨ts, Or.inl h, h'⟩
      · exact ⟨ts, Or.inr h, h'⟩
    · rintro ⟨ts, h | h, h'⟩
      · exact Or.inl ⟨ts, h, h'⟩
      · exact Or.inr ⟨ts, h, h'⟩
  | or φ ψ ih₁ ih₂ =>
    simp only [occList, List.mem_append, ih₁, ih₂, Formula.atoms, Set.mem_union]
    constructor
    · rintro (⟨ts, h, h'⟩ | ⟨ts, h, h'⟩)
      · exact ⟨ts, Or.inl h, h'⟩
      · exact ⟨ts, Or.inr h, h'⟩
    · rintro ⟨ts, h | h, h'⟩
      · exact Or.inl ⟨ts, h, h'⟩
      · exact Or.inr ⟨ts, h, h'⟩
  | ex v φ ih => simpa [occList, Formula.atoms] using ih
  | all v φ ih => simpa [occList, Formula.atoms] using ih
  | exGe n v φ ih => simpa [occList, Formula.atoms] using ih

/-- The predicates of a formula are finitely many, as many as the distinct occurrences. -/
theorem preds_eq (φ : Formula ℕ ℕ) : φ.preds = ↑(occList φ).toFinset := by
  ext p
  simp [mem_occList]

/-- The name of an occurrence has fewer binary digits than the formula has tokens. -/
theorem bits_lt_of_mem_occList {φ : Formula ℕ ℕ} {p : ℕ × ℕ} (h : p ∈ occList φ) :
    (Nat.bits p.1).length < (tokens φ).length := by
  induction φ with
  | verum => simp [occList] at h
  | atom a =>
    rcases a with _ | ⟨_ | _, _, _⟩ | ⟨Q, ts⟩ <;> simp [occList] at h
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

/-- The number of occurrences is at most the size. -/
theorem length_occList_le_size (φ : Formula ℕ ℕ) : (occList φ).length ≤ φ.size := by
  induction φ with
  | verum => simp [occList]
  | atom a => rcases a with _ | ⟨_ | _, _, _⟩ | _ <;> simp [occList, Formula.size, Atom.size]
  | neg φ ih => simp only [occList, Formula.size]; omega
  | and φ ψ ih₁ ih₂ => simp only [occList, Formula.size, List.length_append]; omega
  | or φ ψ ih₁ ih₂ => simp only [occList, Formula.size, List.length_append]; omega
  | ex v φ ih => simp only [occList, Formula.size]; omega
  | all v φ ih => simp only [occList, Formula.size]; omega
  | exGe n v φ ih => simp only [occList, Formula.size]; omega

/-- Whether a token is the token of a predicate. -/
def isRelTok : Token → Bool
  | .rel => true
  | _ => false

/-- The number of predicate tokens is the number of occurrences. -/
theorem count_rel_tokens (φ : Formula ℕ ℕ) :
    ((tokens φ).filter isRelTok).length = (occList φ).length := by
  have hn : ∀ n, (numTokens n).filter isRelTok = [] := by
    intro n
    rw [List.filter_eq_nil_iff]
    intro t ht
    simp only [numTokens, List.mem_append, List.mem_map, List.mem_singleton] at ht
    rcases ht with ⟨b, -, rfl⟩ | rfl
    · cases b <;> simp [isRelTok]
    · simp [isRelTok]
  have ht : ∀ s : Term ℕ, (termTokens s).filter isRelTok = [] := by
    intro s
    rcases s with v | c
    · cases v <;> rfl
    · simp [termTokens, isRelTok, hn]
  have hts : ∀ ts : List (Term ℕ), (ts.flatMap termTokens).filter isRelTok = [] := by
    intro ts
    induction ts with
    | nil => rfl
    | cons s ts ih => simp [List.filter_append, ht s, ih]
  induction φ with
  | verum => simp [tokens, occList, isRelTok]
  | atom a =>
    rcases a with ⟨s, t⟩ | ⟨_ | _, s, t⟩ | ⟨Q, ts⟩
    · simp [tokens, atomTokens, occList, isRelTok, ht]
    · simp [tokens, atomTokens, ordTokens, occList, isRelTok, ht, hn]
    · simp [tokens, atomTokens, ordTokens, occList, isRelTok, ht, hn]
    · simp only [tokens, atomTokens, occList]
      rw [List.filter_cons_of_pos rfl]
      simp [List.filter_append, hts, hn, isRelTok]
  | neg φ ih => simpa [tokens, occList, isRelTok] using ih
  | and φ ψ ih₁ ih₂ => simp [tokens, occList, isRelTok, ih₁, ih₂]
  | or φ ψ ih₁ ih₂ => simp [tokens, occList, isRelTok, ih₁, ih₂]
  | ex v φ ih => cases v <;> simpa [tokens, occList, isRelTok, varToken] using ih
  | all v φ ih => cases v <;> simpa [tokens, occList, isRelTok, varToken] using ih
  | exGe n v φ ih =>
    cases v <;> simp [tokens, occList, isRelTok, varToken, hn, ih]

/-- A key has `2L + 1` bits. -/
theorem length_kwM (L : ℕ) (p : ℕ × ℕ) : (kwM L p).length = 2 * L + 1 := by
  simp [kwM, padKey]

/-- Keys of occurrences with one or two terms and short names are equal exactly if the
occurrences are. -/
theorem kwM_inj {L : ℕ} {p q : ℕ × ℕ} (hp : p.2 = 1 ∨ p.2 = 2) (hq : q.2 = 1 ∨ q.2 = 2)
    (hp' : (Nat.bits p.1).length ≤ L) (hq' : (Nat.bits q.1).length ≤ L) :
    kwM L p = kwM L q ↔ p = q := by
  constructor
  · intro h
    simp only [kwM, List.cons.injEq] at h
    obtain ⟨h₁, h₂⟩ := h
    have h₃ := congrArg unpadKey h₂
    rw [unpadKey_padKey L _ hp', unpadKey_padKey L _ hq'] at h₃
    have h₄ := nat_bits_injective h₃
    have h₅ : p.2 = q.2 := by
      rcases hp with hp | hp <;> rcases hq with hq | hq <;> simp_all
    exact Prod.ext h₄ h₅
  · rintro rfl
    rfl

/-- The `j`-th key of the keys of a list of occurrences. -/
theorem key_at (L : ℕ) (l : List (ℕ × ℕ)) (j : ℕ) (hj : j < l.length) :
    ((l.flatMap (kwM L)).drop (j * (2 * L + 1))).take (2 * L + 1) = kwM L l[j] := by
  rw [List.flatMap_def, take_drop_flatten (2 * L + 1) _ (by
    intro x hx
    obtain ⟨p, -, rfl⟩ := List.mem_map.1 hx
    exact length_kwM L p)]
  simp [hj]

/-! ### Lines as read off the memory -/

/-- The numbers fixed by the input and the guessed run: the number `N` of names, the number
`m` of existential conjuncts, the bound `L`, the number of occurrences of predicates and the
places of the first occurrences of the predicates. -/
structure Hd where
  /-- The number of names `0, …, N - 1`. -/
  N : ℕ
  /-- The number of existential conjuncts. -/
  m : ℕ
  /-- The bound `L`. -/
  L : ℕ
  /-- The number of occurrences of predicates. -/
  K0 : ℕ
  /-- The places of the first occurrences of the predicates. -/
  fst : ℕ → Prop

/-- A line as read off the memory: the distinguished element, the domain, the sets `B^{δ,η}`,
the witnesses, the two orders and the successor, a relation for every occurrence of a
predicate, and the truth of `χ` and of the `χₜ` at pairs. -/
structure View where
  /-- The distinguished element. -/
  a : ℕ
  /-- The domain. -/
  dm : ℕ → Prop
  /-- The sets `B^{δ,η}`. -/
  B : Side → Extreme → ℕ → Prop
  /-- The recorded witnesses. -/
  ws : ℕ → ℕ → Prop
  /-- The order `⪯₁`. -/
  o1 : ℕ → ℕ → Prop
  /-- The order `⪯₂`. -/
  o2 : ℕ → ℕ → Prop
  /-- The successor `S₂`. -/
  s2 : ℕ → ℕ → Prop
  /-- The relation of an occurrence of a predicate. -/
  r : ℕ → ℕ → ℕ → Prop
  /-- The truth of `χ`. -/
  e0 : ℕ → ℕ → Prop
  /-- The truth of `χₜ`. -/
  es : ℕ → ℕ → ℕ → Prop

/-- The truth in a line of the occurrence `p` of a predicate at `b` (and `c` if it has two
terms). -/
def relOcc (ℓ : Line ℕ ℕ ℕ) (p : ℕ × ℕ) (b c : ℕ) : Prop :=
  ℓ.str.rel p.1 (if p.2 = 2 then [b, c] else [b])

/-- The numbers of the header are those of a sentence in Scott normal form with the
occurrences `occs`. -/
structure HdF (H : Hd) (occs : List (ℕ × ℕ)) {m : ℕ} (χ : Formula ℕ ℕ)
    (χs : Fin m → Formula ℕ ℕ) : Prop where
  /-- The sentence is in Scott normal form. -/
  nf : IsNormalForm O χ χs
  /-- The occurrences are those of the sentence. -/
  occ : occs = occList (scott χ χs)
  /-- Their number. -/
  K0 : H.K0 = occs.length
  /-- The first occurrences. -/
  fst : ∀ j < H.K0, (H.fst j ↔ ∀ j' < j, occs[j']? ≠ occs[j]?)
  /-- The number of existential conjuncts. -/
  m : H.m = m
  /-- The bound. -/
  L : H.L = boundL χ χs
  /-- The number of names. -/
  N : H.N = 2 * H.L + 1

/-- A view represents a line: they agree on everything that matters. -/
structure Rep (H : Hd) (occs : List (ℕ × ℕ)) {m : ℕ} (χ : Formula ℕ ℕ)
    (χs : Fin m → Formula ℕ ℕ) (V : View) (ℓ : Line ℕ ℕ ℕ) : Prop where
  /-- The distinguished element. -/
  a : V.a = ℓ.a
  /-- The domain. -/
  dom : ∀ n, n ∈ ℓ.dom ↔ n < H.N ∧ V.dm n
  /-- The sets `B^{δ,η}`. -/
  B : ∀ δ η n, n ∈ ℓ.B δ η ↔ n < H.N ∧ V.B δ η n
  /-- The witnesses. -/
  ws : ∀ b ∈ ℓ.dom, ∀ c, c ∈ ℓ.wst b ↔ c < H.N ∧ V.ws b c
  /-- The order `⪯₁`. -/
  o1 : ∀ b ∈ ℓ.dom, ∀ c ∈ ℓ.dom, V.o1 b c ↔ ℓ.str.ord (.le 1) b c
  /-- The order `⪯₂`. -/
  o2 : ∀ b ∈ ℓ.dom, ∀ c ∈ ℓ.dom, V.o2 b c ↔ ℓ.str.ord (.le 2) b c
  /-- The successor. -/
  s2 : ∀ b ∈ ℓ.dom, ∀ c ∈ ℓ.dom, V.s2 b c ↔ ℓ.str.ord (.succ 2) b c
  /-- The first occurrences of predicates. -/
  r : ∀ j < H.K0, H.fst j → ∀ b ∈ ℓ.dom, ∀ c ∈ ℓ.dom, V.r j b c ↔ relOcc ℓ (occs.getD j (0, 0)) b c
  /-- The truth of `χ`. -/
  e0 : ∀ b ∈ ℓ.dom, ∀ c ∈ ℓ.dom, V.e0 b c ↔ ℓ.str.Sat (asg b c) χ
  /-- The truth of the `χₜ`. -/
  es : ∀ t : Fin m, ∀ b ∈ ℓ.dom, ∀ c ∈ ℓ.dom, V.es t b c ↔ ℓ.str.Sat (asg b c) (χs t)

/-- A linear order on the domain, read off a view. -/
def LinV (N : ℕ) (dm : ℕ → Prop) (o : ℕ → ℕ → Prop) : Prop :=
  (∀ b < N, dm b → o b b) ∧ (∀ b < N, ∀ c < N, dm b → dm c → o b c → o c b → b = c) ∧
  (∀ b < N, ∀ c < N, ∀ d < N, dm b → dm c → dm d → o b c → o c d → o b d) ∧
  (∀ b < N, ∀ c < N, dm b → dm c → o b c ∨ o c b)

/-- The two sides of a view. -/
def inSide (V : View) : Side → ℕ → Prop
  | .below, c => V.dm c ∧ V.o2 c V.a
  | .above, c => V.dm c ∧ (V.o2 V.a c ∧ ¬ V.o2 c V.a)

/-- `c` lies strictly on the side of `b` counted by `η`: to the left for `min`, to the right
for `max`. -/
def stv {U : Type} (o : U → U → Prop) : Extreme → U → U → Prop
  | .min, c, b => o c b ∧ ¬ o b c
  | .max, c, b => o b c ∧ ¬ o c b

/-- The `1`-type of `b` in one view is that of `c` in another. -/
def tpEq (H : Hd) (V : View) (b : ℕ) (V' : View) (c : ℕ) : Prop :=
  (V.o1 b b ↔ V'.o1 c c) ∧ (V.o2 b b ↔ V'.o2 c c) ∧ (V.s2 b b ↔ V'.s2 c c) ∧
    ∀ j < H.K0, H.fst j → (V.r j b b ↔ V'.r j c c)

/-- The conditions on a single line, read off a view. -/
structure ValidV (H : Hd) (V : View) : Prop where
  /-- The name `0` is not used. -/
  z0 : ¬ V.dm 0
  /-- At most `L` elements. -/
  card : {n | n < H.N ∧ V.dm n}.ncard ≤ H.L
  /-- The distinguished element is a name. -/
  aN : V.a < H.N
  /-- The distinguished element belongs to the line. -/
  adm : V.dm V.a
  /-- `B^{δ,η} ⊆ P`. -/
  Bsub : ∀ δ η, ∀ n < H.N, V.B δ η n → V.dm n
  /-- `wst(b) ⊆ P ∖ {b}`. -/
  wsub : ∀ b < H.N, V.dm b → ∀ c < H.N, V.ws b c → V.dm c ∧ c ≠ b
  /-- At most `m` recorded witnesses. -/
  wcard : ∀ b < H.N, V.dm b → {c | c < H.N ∧ V.ws b c}.ncard ≤ H.m
  /-- `⪯₁` is a linear order. -/
  lin1 : LinV H.N V.dm V.o1
  /-- `⪯₂` is a linear order. -/
  lin2 : LinV H.N V.dm V.o2
  /-- `χ` holds at all pairs. -/
  ev0 : ∀ b < H.N, ∀ c < H.N, V.dm b → V.dm c → V.e0 b c
  /-- Every `S₂`-edge points to the immediate successor. -/
  succ : ∀ b < H.N, ∀ c < H.N, V.dm b → V.dm c → V.s2 b c →
    (V.o2 b c ∧ ¬ V.o2 c b) ∧
      ¬ ∃ d < H.N, V.dm d ∧ (V.o2 b d ∧ ¬ V.o2 d b) ∧ (V.o2 d c ∧ ¬ V.o2 c d)
  /-- (L2). -/
  ext : ∀ δ η, ∀ b < H.N, V.dm b → (V.B δ η b ↔ inSide V δ b ∧
    {c | c < H.N ∧ (inSide V δ c ∧ tpEq H V c V b) ∧ stv V.o1 η c b}.ncard < H.m + 1)
  /-- (L3). -/
  wit : ∀ t < H.m, ∃ c < H.N, V.ws V.a c ∧ V.es t V.a c

/-- At most `L` elements, named in `{1, …, 2L}`. -/
def SmallL (H : Hd) (ℓ : Line ℕ ℕ ℕ) : Prop :=
  ℓ.dom.ncard ≤ H.L ∧ ∀ n ∈ ℓ.dom, 1 ≤ n ∧ n ≤ 2 * H.L

/-- The line is initial, read off a view. -/
def InitV (H : Hd) (V : View) : Prop := ∀ b < H.N, (V.dm b ∧ V.o2 b V.a) ↔ b = V.a

/-- The line is final, read off a view. -/
def FinalV (H : Hd) (V : View) : Prop :=
  ∀ b < H.N, ¬ (V.dm b ∧ (V.o2 V.a b ∧ ¬ V.o2 b V.a))

/-- The gluing rules for two consecutive lines, read off their views. -/
structure GlueV (H : Hd) (V V' : View) : Prop where
  /-- (G1): membership. -/
  mem : V.dm V'.a ∧ V'.dm V.a
  /-- (G1): the successor. -/
  succ : V.s2 V.a V'.a ∧ V'.s2 V.a V'.a
  /-- (G2): the same substructure. -/
  same : ∀ b < H.N, ∀ c < H.N, (V.dm b ∧ V'.dm b) → (V.dm c ∧ V'.dm c) →
    ((V.o1 b c ↔ V'.o1 b c) ∧ (V.o2 b c ↔ V'.o2 b c) ∧ (V.s2 b c ↔ V'.s2 b c)) ∧
      ∀ j < H.K0, H.fst j → (V.r j b c ↔ V'.r j b c)
  /-- (G2): witness continuity. -/
  wst : ∀ b < H.N, (V.dm b ∧ V'.dm b) → ∀ c < H.N, (V.ws b c ∧ V'.dm c ↔ V'.ws b c ∧ V.dm c)
  /-- (G3), above. -/
  above : ∀ b < H.N, (V.dm b ∧ (V.o2 V.a b ∧ ¬ V.o2 b V.a)) ∧ b ≠ V'.a →
    V'.dm b ∧ (V'.o2 V'.a b ∧ ¬ V'.o2 b V'.a)
  /-- (G3), below. -/
  below : ∀ b < H.N, (V'.dm b ∧ V'.o2 b V'.a) ∧ b ≠ V'.a → V.dm b ∧ V.o2 b V.a
  /-- (G4), below. -/
  g4b : ∀ η, ∀ b < H.N, (V.dm b ∨ V'.dm b) →
    (V'.B .below η b ↔ (V.B .below η b ∨ b = V'.a) ∧
      {c | c < H.N ∧ ((V.B .below η c ∨ c = V'.a) ∧ tpEq H V c V b) ∧ stv V.o1 η c b}.ncard <
        H.m + 1) ∧ (V'.B .below η b → tpEq H V' b V b)
  /-- (G4), above. -/
  g4a : ∀ η, ∀ b < H.N, (V.dm b ∨ V'.dm b) →
    (V.B .above η b ↔ (V'.B .above η b ∨ b = V'.a) ∧
      {c | c < H.N ∧ ((V'.B .above η c ∨ c = V'.a) ∧ tpEq H V' c V' b) ∧ stv V'.o1 η c b}.ncard <
        H.m + 1) ∧ (V.B .above η b → tpEq H V b V' b)

/-! ### First places in lists, extremal elements and occurrences of predicates -/

/-- An entry of a list has a first place. -/
theorem exists_first {α : Type} (l : List α) {p : α} (hp : p ∈ l) :
    ∃ j : ℕ, j < l.length ∧ l[j]? = some p ∧ ∀ j' < j, l[j']? ≠ l[j]? := by
  classical
  have hex : ∃ j : ℕ, l[j]? = some p := by
    obtain ⟨j, hj, h⟩ := List.getElem_of_mem hp
    exact ⟨j, by simp [hj, h]⟩
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex, fun j' hj' h => ?_⟩
  · have := Nat.find_spec hex
    by_contra h
    rw [List.getElem?_eq_none (by omega)] at this
    simp at this
  · rw [Nat.find_spec hex] at h
    exact Nat.find_min hex hj' h

/-- Two first places of the same entry are equal. -/
theorem first_unique {α : Type} {l : List α} {j j' : ℕ}
    (h : ∀ i < j, l[i]? ≠ l[j]?) (h' : ∀ i < j', l[i]? ≠ l[j']?) (he : l[j]? = l[j']?) :
    j = j' := by
  rcases Nat.lt_trichotomy j j' with hlt | heq | hlt
  · exact absurd he (h' j hlt)
  · exact heq
  · exact absurd he.symm (h j' hlt)

/-- The extremal elements of every type, as a condition on each element. -/
theorem extremal_iff {U T : Type} (OT : Set T) (le : U → U → Prop) (k : ℕ) (η : Extreme)
    (S X : Set U) (tpS tpX : U → T) (hS : ∀ b ∈ S, tpS b ∈ OT) (hX : ∀ b ∈ X, tpX b ∈ OT) :
    (∀ α ∈ OT, {b | b ∈ S ∧ tpS b = α} = extremal le k η {b | b ∈ X ∧ tpX b = α}) ↔
      ∀ b, (b ∈ S ↔ b ∈ X ∧
        {c | (c ∈ X ∧ tpX c = tpX b) ∧ stv le η c b}.ncard < k) ∧ (b ∈ S → tpS b = tpX b) := by
  have hext : ∀ Y : Set U, ∀ b, b ∈ extremal le k η Y ↔
      b ∈ Y ∧ {c | c ∈ Y ∧ stv le η c b}.ncard < k := by
    intro Y b
    cases η <;> rfl
  constructor
  · intro h b
    have h₁ : b ∈ S → b ∈ X ∧ tpX b = tpS b ∧
        {c | (c ∈ X ∧ tpX c = tpS b) ∧ stv le η c b}.ncard < k := by
      intro hb
      have hm : b ∈ {x | x ∈ S ∧ tpS x = tpS b} := ⟨hb, rfl⟩
      rw [h _ (hS b hb), hext] at hm
      exact ⟨hm.1.1, hm.1.2, hm.2⟩
    refine ⟨⟨fun hb => ?_, fun ⟨hbX, hc⟩ => ?_⟩, fun hb => (h₁ hb).2.1.symm⟩
    · obtain ⟨hbX, htp, hc⟩ := h₁ hb
      rw [htp]
      exact ⟨hbX, hc⟩
    · have hm : b ∈ extremal le k η {x | x ∈ X ∧ tpX x = tpX b} :=
        (hext _ b).2 ⟨⟨hbX, rfl⟩, hc⟩
      rw [← h _ (hX b hbX)] at hm
      exact hm.1
  · intro h α _
    ext b
    rw [hext]
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hb, rfl⟩
      obtain ⟨hbX, hc⟩ := (h b).1.1 hb
      rw [(h b).2 hb]
      exact ⟨⟨hbX, rfl⟩, hc⟩
    · rintro ⟨⟨hbX, rfl⟩, hc⟩
      have hb := (h b).1.2 ⟨hbX, hc⟩
      exact ⟨hb, (h b).2 hb⟩

/-- Every occurrence of a predicate is a predicate of the sentence. -/
theorem occ_mem_preds {H : Hd} {occs : List (ℕ × ℕ)} {m : ℕ} {χ : Formula ℕ ℕ}
    {χs : Fin m → Formula ℕ ℕ} (hH : HdF H occs χ χs) {j : ℕ} (hj : j < H.K0) :
    occs.getD j (0, 0) ∈ (scott χ χs).preds := by
  have hj' : j < occs.length := hH.K0 ▸ hj
  rw [List.getD_eq_getElem _ _ hj', ← mem_occList, ← hH.occ]
  exact List.getElem_mem hj'

/-- Every occurrence of a predicate is unary or binary. -/
theorem arity_occ {H : Hd} {occs : List (ℕ × ℕ)} {m : ℕ} {χ : Formula ℕ ℕ}
    {χs : Fin m → Formula ℕ ℕ} (hH : HdF H occs χ χs) {j : ℕ} (hj : j < H.K0) :
    (occs.getD j (0, 0)).2 = 1 ∨ (occs.getD j (0, 0)).2 = 2 :=
  hH.nf.2.2.2.2 _ (occ_mem_preds hH hj)

/-- Two first occurrences of the same predicate are at the same place. -/
theorem fst_eq {H : Hd} {occs : List (ℕ × ℕ)} {m : ℕ} {χ : Formula ℕ ℕ}
    {χs : Fin m → Formula ℕ ℕ} (hH : HdF H occs χ χs) {j j' : ℕ} (hj : j < H.K0)
    (hj' : j' < H.K0) (hf : H.fst j) (hf' : H.fst j')
    (he : occs.getD j (0, 0) = occs.getD j' (0, 0)) : j = j' := by
  have hl : j < occs.length := hH.K0 ▸ hj
  have hl' : j' < occs.length := hH.K0 ▸ hj'
  refine first_unique ((hH.fst j hj).1 hf) ((hH.fst j' hj').1 hf') ?_
  rw [List.getD_eq_getElem _ _ hl, List.getD_eq_getElem _ _ hl'] at he
  rw [List.getElem?_eq_getElem hl, List.getElem?_eq_getElem hl', he]

/-- A unary or binary occurrence at a repeated element is the predicate at the repeated
element. -/
theorem relOcc_self (ℓ : Line ℕ ℕ ℕ) {p : ℕ × ℕ} (hp : p.2 = 1 ∨ p.2 = 2) (b : ℕ) :
    relOcc ℓ p b b = ℓ.str.rel p.1 (List.replicate p.2 b) := by
  rcases hp with h | h <;> simp [relOcc, h]

/-- Every predicate of the sentence has a first occurrence. -/
theorem exists_fst {H : Hd} {occs : List (ℕ × ℕ)} {m : ℕ} {χ : Formula ℕ ℕ}
    {χs : Fin m → Formula ℕ ℕ} (hH : HdF H occs χ χs) {p : ℕ × ℕ}
    (hp : p ∈ (scott χ χs).preds) : ∃ j < H.K0, H.fst j ∧ occs.getD j (0, 0) = p := by
  have hp' : p ∈ occs := by rw [hH.occ, mem_occList]; exact hp
  obtain ⟨j, hjl, hjp, hjf⟩ := exists_first occs hp'
  have hj : j < H.K0 := hH.K0 ▸ hjl
  exact ⟨j, hj, (hH.fst j hj).2 hjf, by simp [List.getD_eq_getElem?_getD, hjp]⟩

/-! ### The line read off a view, and conditions on views as conditions on lines -/

/-- The line read off a view: the domain and the sets are cut at `N`, and a predicate holds
where its first occurrence holds. -/
def decL (H : Hd) (occs : List (ℕ × ℕ)) (V : View) : Line ℕ ℕ ℕ where
  str :=
    { rel := fun P ts => ∃ j < H.K0, H.fst j ∧ (occs.getD j (0, 0)).1 = P ∧
        (occs.getD j (0, 0)).2 = ts.length ∧ V.r j (ts.getD 0 0) (ts.getD 1 0)
      const := fun _ => 0
      ord := fun o b c => (o = .le 1 ∧ V.o1 b c) ∨ (o = .le 2 ∧ V.o2 b c) ∨
        (o = .succ 2 ∧ V.s2 b c) }
  dom := {n | n < H.N ∧ V.dm n}
  a := V.a
  B := fun δ η => {n | n < H.N ∧ V.B δ η n}
  wst := fun b => {c | c < H.N ∧ V.ws b c}

/-- The line read off a view is represented by the view, once the truth of `χ` and of the
`χₜ` is that in this line, and unary occurrences do not depend on their second name. -/
theorem rep_decL {H : Hd} {occs : List (ℕ × ℕ)} {m : ℕ} {χ : Formula ℕ ℕ}
    {χs : Fin m → Formula ℕ ℕ} (hH : HdF H occs χ χs) (V : View)
    (hr : ∀ j < H.K0, (occs.getD j (0, 0)).2 ≠ 2 → ∀ b c c', V.r j b c ↔ V.r j b c')
    (he0 : ∀ b c, V.e0 b c ↔ (decL H occs V).str.Sat (asg b c) χ)
    (hes : ∀ t : Fin m, ∀ b c, V.es t b c ↔ (decL H occs V).str.Sat (asg b c) (χs t)) :
    Rep H occs χ χs V (decL H occs V) := by
  refine ⟨rfl, fun _ => Iff.rfl, fun _ _ _ => Iff.rfl, fun _ _ _ => Iff.rfl, ?_, ?_, ?_, ?_,
    fun b _ c _ => he0 b c, fun t b _ c _ => hes t b c⟩
  · intro b _ c _
    simp [decL]
  · intro b _ c _
    simp [decL]
  · intro b _ c _
    simp [decL]
  · intro j hj hf b _ c _
    simp only [relOcc, decL]
    constructor
    · intro h
      refine ⟨j, hj, hf, rfl, ?_, ?_⟩
      · rcases arity_occ hH hj with h1 | h1 <;> rw [h1] <;> rfl
      · rcases arity_occ hH hj with h1 | h1
        · rw [h1]
          exact (hr j hj (by omega) b c 0).1 h
        · rw [h1]
          exact h
    · rintro ⟨j', hj', hf', h1, h2, h3⟩
      have hp : occs.getD j' (0, 0) = occs.getD j (0, 0) := by
        refine Prod.ext h1 ?_
        rw [h2]
        rcases arity_occ hH hj with h | h <;> rw [h] <;> rfl
      obtain rfl := fst_eq hH hj' hj hf' hf hp
      rcases arity_occ hH hj with h4 | h4
      · rw [h4] at h3
        exact (hr j' hj (by omega) b 0 c).1 h3
      · rw [h4] at h3
        exact h3

/-- Equality of `1`-types, read off views. -/
theorem tpEq_iff {H : Hd} {occs : List (ℕ × ℕ)} {m : ℕ} {χ : Formula ℕ ℕ}
    {χs : Fin m → Formula ℕ ℕ} (hH : HdF H occs χ χs) {V V' : View} {ℓ ℓ' : Line ℕ ℕ ℕ}
    (hR : Rep H occs χ χs V ℓ) (hR' : Rep H occs χ χs V' ℓ') {b c : ℕ} (hb : b ∈ ℓ.dom)
    (hc : c ∈ ℓ'.dom) :
    tpEq H V b V' c ↔ tp1 O (scott χ χs) ℓ.str b = tp1 O (scott χ χs) ℓ'.str c := by
  rw [tp1_eq_iff hH.nf.2.2.2.1]
  simp only [tpEq, O, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq]
  rw [hR.o1 b hb b hb, hR'.o1 c hc c hc, hR.o2 b hb b hb, hR'.o2 c hc c hc, hR.s2 b hb b hb,
    hR'.s2 c hc c hc, and_assoc, and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · intro h p hp
    obtain ⟨j, hj, hf, hg⟩ := exists_fst hH hp
    have := h j hj hf
    rw [hR.r j hj hf b hb b hb, hR'.r j hj hf c hc c hc, hg,
      relOcc_self _ (hH.nf.2.2.2.2 p hp), relOcc_self _ (hH.nf.2.2.2.2 p hp)] at this
    exact this
  · intro h j hj hf
    rw [hR.r j hj hf b hb b hb, hR'.r j hj hf c hc c hc, relOcc_self _ (arity_occ hH hj),
      relOcc_self _ (arity_occ hH hj)]
    exact h _ (occ_mem_preds hH hj)

/-- A condition on the names of a domain is one on its elements. -/
theorem forall_dom_iff {N : ℕ} {D : Set ℕ} {dm : ℕ → Prop} (hd : ∀ n, n ∈ D ↔ n < N ∧ dm n)
    {P Q : ℕ → Prop} (h : ∀ b ∈ D, P b ↔ Q b) : (∀ b < N, dm b → P b) ↔ ∀ b ∈ D, Q b := by
  constructor
  · intro h' b hb
    exact (h b hb).1 (h' b ((hd b).1 hb).1 ((hd b).1 hb).2)
  · intro h' b hbN hbd
    have hb := (hd b).2 ⟨hbN, hbd⟩
    exact (h b hb).2 (h' b hb)

/-- A condition on the pairs of names of a domain is one on its pairs of elements. -/
theorem forall2_dom_iff {N : ℕ} {D : Set ℕ} {dm : ℕ → Prop} (hd : ∀ n, n ∈ D ↔ n < N ∧ dm n)
    {P Q : ℕ → ℕ → Prop} (h : ∀ b ∈ D, ∀ c ∈ D, P b c ↔ Q b c) :
    (∀ b < N, ∀ c < N, dm b → dm c → P b c) ↔ ∀ b ∈ D, ∀ c ∈ D, Q b c := by
  constructor
  · intro h' b hb c hc
    exact (h b hb c hc).1 (h' b ((hd b).1 hb).1 c ((hd c).1 hc).1 ((hd b).1 hb).2 ((hd c).1 hc).2)
  · intro h' b hbN c hcN hbd hcd
    have hb := (hd b).2 ⟨hbN, hbd⟩
    have hc := (hd c).2 ⟨hcN, hcd⟩
    exact (h b hb c hc).2 (h' b hb c hc)

/-- A condition on the triples of names of a domain is one on its triples of elements. -/
theorem forall3_dom_iff {N : ℕ} {D : Set ℕ} {dm : ℕ → Prop} (hd : ∀ n, n ∈ D ↔ n < N ∧ dm n)
    {P Q : ℕ → ℕ → ℕ → Prop} (h : ∀ b ∈ D, ∀ c ∈ D, ∀ e ∈ D, P b c e ↔ Q b c e) :
    (∀ b < N, ∀ c < N, ∀ e < N, dm b → dm c → dm e → P b c e) ↔
      ∀ b ∈ D, ∀ c ∈ D, ∀ e ∈ D, Q b c e := by
  constructor
  · intro h' b hb c hc e he
    exact (h b hb c hc e he).1 (h' b ((hd b).1 hb).1 c ((hd c).1 hc).1 e ((hd e).1 he).1
      ((hd b).1 hb).2 ((hd c).1 hc).2 ((hd e).1 he).2)
  · intro h' b hbN c hcN e heN hbd hcd hed
    have hb := (hd b).2 ⟨hbN, hbd⟩
    have hc := (hd c).2 ⟨hcN, hcd⟩
    have he := (hd e).2 ⟨heN, hed⟩
    exact (h b hb c hc e he).2 (h' b hb c hc e he)

/-- An existence among the names of a domain is one among its elements. -/
theorem exists_dom_iff {N : ℕ} {D : Set ℕ} {dm : ℕ → Prop} (hd : ∀ n, n ∈ D ↔ n < N ∧ dm n)
    {P Q : ℕ → Prop} (h : ∀ b ∈ D, P b ↔ Q b) : (∃ b < N, dm b ∧ P b) ↔ ∃ b ∈ D, Q b := by
  constructor
  · rintro ⟨b, hbN, hbd, hP⟩
    have hb := (hd b).2 ⟨hbN, hbd⟩
    exact ⟨b, hb, (h b hb).1 hP⟩
  · rintro ⟨b, hb, hQ⟩
    exact ⟨b, ((hd b).1 hb).1, ((hd b).1 hb).2, (h b hb).2 hQ⟩

/-- A linear order on a domain, read off the names. -/
theorem linOrd_iff {N : ℕ} {D : Set ℕ} {dm : ℕ → Prop} (hd : ∀ n, n ∈ D ↔ n < N ∧ dm n)
    {o o' : ℕ → ℕ → Prop} (ho : ∀ b ∈ D, ∀ c ∈ D, o b c ↔ o' b c) :
    LinV N dm o ↔ IsLinOrdOn D o' := by
  have h1 := forall_dom_iff hd fun b hb => ho b hb b hb
  have h2 := forall2_dom_iff hd fun b hb c hc =>
    imp_congr (ho b hb c hc) (imp_congr (ho c hc b hb) (Iff.refl (b = c)))
  have h3 := forall3_dom_iff hd fun b hb c hc e he =>
    imp_congr (ho b hb c hc) (imp_congr (ho c hc e he) (ho b hb e he))
  have h4 := forall2_dom_iff hd fun b hb c hc => or_congr (ho b hb c hc) (ho c hc b hb)
  constructor
  · rintro ⟨g1, g2, g3, g4⟩
    exact ⟨h1.1 g1, h2.1 g2, h3.1 g3, h4.1 g4⟩
  · rintro ⟨g1, g2, g3, g4⟩
    exact ⟨h1.2 g1, h2.2 g2, h3.2 g3, h4.2 g4⟩

/-- The sides of a line lie in its domain. -/
theorem side_sub (ℓ : Line ℕ ℕ ℕ) (δ : Side) : ℓ.side δ ⊆ ℓ.dom := by
  cases δ <;> exact fun _ h => h.1

/-- The sides of a represented line, read off its view. -/
theorem mem_side_iff {H : Hd} {occs : List (ℕ × ℕ)} {m : ℕ} {χ : Formula ℕ ℕ}
    {χs : Fin m → Formula ℕ ℕ} {V : View} {ℓ : Line ℕ ℕ ℕ} (hR : Rep H occs χ χs V ℓ)
    (ha : ℓ.a ∈ ℓ.dom) (δ : Side) (b : ℕ) : b ∈ ℓ.side δ ↔ b < H.N ∧ inSide V δ b := by
  by_cases hb : b ∈ ℓ.dom
  · obtain ⟨hN, hd⟩ := (hR.dom b).1 hb
    cases δ <;> simp only [Line.side, Line.below, Line.above, inSide, strict,
      Set.mem_ofPred_eq, hR.a, hR.o2 b hb _ ha, hR.o2 _ ha b hb, hb, hN, hd, true_and]
  · have h : ¬ (b < H.N ∧ V.dm b) := fun h => hb ((hR.dom b).2 h)
    refine iff_of_false (fun h' => hb (side_sub ℓ δ h')) fun h' => h ⟨h'.1, ?_⟩
    cases δ <;> exact h'.2.1

/-- The strict sides of `⪯₁`, read off a view. -/
theorem stv_iff {H : Hd} {occs : List (ℕ × ℕ)} {m : ℕ} {χ : Formula ℕ ℕ}
    {χs : Fin m → Formula ℕ ℕ} {V : View} {ℓ : Line ℕ ℕ ℕ} (hR : Rep H occs χ χs V ℓ)
    {b c : ℕ} (hc : c ∈ ℓ.dom) (hb : b ∈ ℓ.dom) (η : Extreme) :
    stv V.o1 η c b ↔ stv (ℓ.str.ord (.le 1)) η c b := by
  cases η <;> simp only [stv, hR.o1 c hc b hb, hR.o1 b hb c hc]

/-- The `1`-types of the elements of a line with linear orders and an irreflexive
successor are realised. -/
theorem tp_mem_oneTypes {m : ℕ} {χ : Formula ℕ ℕ} {χs : Fin m → Formula ℕ ℕ}
    (hnf : IsNormalForm O χ χs) {ℓ : Line ℕ ℕ ℕ}
    (h1 : IsLinOrdOn ℓ.dom (ℓ.str.ord (.le 1))) (h2 : IsLinOrdOn ℓ.dom (ℓ.str.ord (.le 2)))
    (hs : ∀ b ∈ ℓ.dom, ∀ c ∈ ℓ.dom, ℓ.str.ord (.succ 2) b c → strict (ℓ.str.ord (.le 2)) b c ∧
      ¬ ∃ d ∈ ℓ.dom, strict (ℓ.str.ord (.le 2)) b d ∧ strict (ℓ.str.ord (.le 2)) d c) :
    ∀ b ∈ ℓ.dom, tp1 O (scott χ χs) ℓ.str b ∈ oneTypes O (scott χ χs) := fun b hb =>
  tp1_mem_oneTypes hnf.2.2.2.1 _ _ (h1.refl b hb) (h2.refl b hb) fun h =>
    (hs b hb b hb h).1.2 (hs b hb b hb h).1.1

/-- The counted elements in (L2), read off a view. -/
theorem cnt_eq {H : Hd} {occs : List (ℕ × ℕ)} {m : ℕ} {χ : Formula ℕ ℕ}
    {χs : Fin m → Formula ℕ ℕ} (hH : HdF H occs χ χs) {V : View} {ℓ : Line ℕ ℕ ℕ}
    (hR : Rep H occs χ χs V ℓ) (ha : ℓ.a ∈ ℓ.dom) (δ : Side) (η : Extreme) {b : ℕ}
    (hb : b ∈ ℓ.dom) :
    {c | (c ∈ ℓ.side δ ∧ tp1 O (scott χ χs) ℓ.str c = tp1 O (scott χ χs) ℓ.str b) ∧
        stv (ℓ.str.ord (.le 1)) η c b} =
      {c | c < H.N ∧ (inSide V δ c ∧ tpEq H V c V b) ∧ stv V.o1 η c b} := by
  ext c
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨hcs, htp⟩, hst⟩
    have hc := side_sub ℓ δ hcs
    obtain ⟨hcN, hi⟩ := (mem_side_iff hR ha δ c).1 hcs
    exact ⟨hcN, ⟨hi, (tpEq_iff hH hR hR hc hb).2 htp⟩, (stv_iff hR hc hb η).2 hst⟩
  · rintro ⟨hcN, ⟨hi, htp⟩, hst⟩
    have hcs := (mem_side_iff hR ha δ c).2 ⟨hcN, hi⟩
    have hc := side_sub ℓ δ hcs
    exact ⟨⟨hcs, (tpEq_iff hH hR hR hc hb).1 htp⟩, (stv_iff hR hc hb η).1 hst⟩

/-! ### The conditions on views decide the conditions on lines and the gluing rules -/

/-- (L2), read off a view. -/
theorem L2_iff {H : Hd} {occs : List (ℕ × ℕ)} {m : ℕ} {χ : Formula ℕ ℕ}
    {χs : Fin m → Formula ℕ ℕ} (hH : HdF H occs χ χs) {V : View} {ℓ : Line ℕ ℕ ℕ}
    (hR : Rep H occs χ χs V ℓ) (ha : ℓ.a ∈ ℓ.dom) (hB : ∀ δ η, ℓ.B δ η ⊆ ℓ.dom)
    (hT : ∀ b ∈ ℓ.dom, tp1 O (scott χ χs) ℓ.str b ∈ oneTypes O (scott χ χs)) :
    (∀ δ η, ∀ b < H.N, V.dm b → (V.B δ η b ↔ inSide V δ b ∧
      {c | c < H.N ∧ (inSide V δ c ∧ tpEq H V c V b) ∧ stv V.o1 η c b}.ncard < H.m + 1)) ↔
    ∀ α ∈ oneTypes O (scott χ χs), ∀ δ η, ℓ.ofType (scott χ χs) α (ℓ.B δ η) =
      ℓ.extreme (m + 1) η (ℓ.ofType (scott χ χs) α (ℓ.side δ)) := by
  have hsw : (∀ α ∈ oneTypes O (scott χ χs), ∀ δ η, ℓ.ofType (scott χ χs) α (ℓ.B δ η) =
      ℓ.extreme (m + 1) η (ℓ.ofType (scott χ χs) α (ℓ.side δ))) ↔
      ∀ δ η, ∀ α ∈ oneTypes O (scott χ χs), ℓ.ofType (scott χ χs) α (ℓ.B δ η) =
        ℓ.extreme (m + 1) η (ℓ.ofType (scott χ χs) α (ℓ.side δ)) :=
    ⟨fun h δ η α hα => h α hα δ η, fun h α hα δ η => h δ η α hα⟩
  rw [hsw]
  refine forall_congr' fun δ => forall_congr' fun η => ?_
  refine Iff.trans ?_ (extremal_iff (oneTypes O (scott χ χs)) (ℓ.str.ord (.le 1)) (m + 1) η
    (ℓ.B δ η) (ℓ.side δ) (tp1 O (scott χ χs) ℓ.str) (tp1 O (scott χ χs) ℓ.str)
    (fun b hb => hT b (hB δ η hb)) (fun b hb => hT b (side_sub ℓ δ hb))).symm
  rw [hH.m]
  constructor
  · intro h b
    refine ⟨?_, fun _ => rfl⟩
    by_cases hb : b ∈ ℓ.dom
    · obtain ⟨hbN, hbd⟩ := (hR.dom b).1 hb
      rw [hR.B δ η b, mem_side_iff hR ha δ b, cnt_eq hH hR ha δ η hb]
      simp only [hbN, true_and]
      exact h b hbN hbd
    · exact iff_of_false (fun h' => hb (hB δ η h')) (fun h' => hb (side_sub ℓ δ h'.1))
  · intro h b hbN hbd
    have hb := (hR.dom b).2 ⟨hbN, hbd⟩
    have := (h b).1
    rw [hR.B δ η b, mem_side_iff hR ha δ b, cnt_eq hH hR ha δ η hb] at this
    simpa only [hbN, true_and] using this

/-- The conditions on a single line, read off a view. -/
theorem valid_iff {H : Hd} {occs : List (ℕ × ℕ)} {m : ℕ} {χ : Formula ℕ ℕ}
    {χs : Fin m → Formula ℕ ℕ} (hH : HdF H occs χ χs) {V : View} {ℓ : Line ℕ ℕ ℕ}
    (hR : Rep H occs χ χs V ℓ) :
    ValidV H V ↔ IsProcessingLine χ χs ℓ ∧ SmallL H ℓ := by
  have hd := hR.dom
  have hB : (∀ δ η, ∀ n < H.N, V.B δ η n → V.dm n) ↔ ∀ δ η, ℓ.B δ η ⊆ ℓ.dom := by
    refine forall_congr' fun δ => forall_congr' fun η =>
      ⟨fun h n hn => ?_, fun h n hnN hn => ?_⟩
    · obtain ⟨hN, hb⟩ := (hR.B δ η n).1 hn
      exact (hd n).2 ⟨hN, h n hN hb⟩
    · exact ((hd n).1 (h ((hR.B δ η n).2 ⟨hnN, hn⟩))).2
  have hW : (∀ b < H.N, V.dm b → ∀ c < H.N, V.ws b c → V.dm c ∧ c ≠ b) ↔
      ∀ b ∈ ℓ.dom, ℓ.wst b ⊆ ℓ.dom \ {b} := by
    refine forall_dom_iff hd fun b hb => ⟨fun h c hc => ?_, fun h c hcN hw => ?_⟩
    · obtain ⟨hcN, hw⟩ := (hR.ws b hb c).1 hc
      obtain ⟨hdc, hne⟩ := h c hcN hw
      exact ⟨(hd c).2 ⟨hcN, hdc⟩, hne⟩
    · obtain ⟨hc, hne⟩ := h ((hR.ws b hb c).2 ⟨hcN, hw⟩)
      exact ⟨((hd c).1 hc).2, hne⟩
  have hWc : (∀ b < H.N, V.dm b → {c | c < H.N ∧ V.ws b c}.ncard ≤ H.m) ↔
      ∀ b ∈ ℓ.dom, (ℓ.wst b).ncard ≤ m := by
    refine forall_dom_iff hd fun b hb => ?_
    rw [hH.m, show {c | c < H.N ∧ V.ws b c} = ℓ.wst b from
      Set.ext fun c => (hR.ws b hb c).symm]
  have hE : (∀ b < H.N, ∀ c < H.N, V.dm b → V.dm c → V.e0 b c) ↔
      (∀ b ∈ ℓ.dom, ℓ.str.Sat (asg b b) χ) ∧
        ∀ b ∈ ℓ.dom, ∀ c ∈ ℓ.dom, b ≠ c → ℓ.str.Sat (asg b c) χ := by
    rw [forall2_dom_iff hd hR.e0]
    constructor
    · intro h
      exact ⟨fun b hb => h b hb b hb, fun b hb c hc _ => h b hb c hc⟩
    · rintro ⟨h1, h2⟩ b hb c hc
      by_cases e : b = c
      · subst e
        exact h1 b hb
      · exact h2 b hb c hc e
  have hS : (∀ b < H.N, ∀ c < H.N, V.dm b → V.dm c → V.s2 b c →
      (V.o2 b c ∧ ¬ V.o2 c b) ∧
        ¬ ∃ d < H.N, V.dm d ∧ (V.o2 b d ∧ ¬ V.o2 d b) ∧ (V.o2 d c ∧ ¬ V.o2 c d)) ↔
      ∀ b ∈ ℓ.dom, ∀ c ∈ ℓ.dom, ℓ.str.ord (.succ 2) b c →
        strict (ℓ.str.ord (.le 2)) b c ∧
          ¬ ∃ d ∈ ℓ.dom, strict (ℓ.str.ord (.le 2)) b d ∧ strict (ℓ.str.ord (.le 2)) d c := by
    refine forall2_dom_iff hd fun b hb c hc => ?_
    have hex : (∃ d < H.N, V.dm d ∧ (V.o2 b d ∧ ¬ V.o2 d b) ∧ (V.o2 d c ∧ ¬ V.o2 c d)) ↔
        ∃ d ∈ ℓ.dom, strict (ℓ.str.ord (.le 2)) b d ∧ strict (ℓ.str.ord (.le 2)) d c :=
      exists_dom_iff hd fun d hd' => by
        simp only [strict, hR.o2 b hb d hd', hR.o2 d hd' b hb, hR.o2 d hd' c hc,
          hR.o2 c hc d hd']
    simp only [hex, strict, hR.s2 b hb c hc, hR.o2 b hb c hc, hR.o2 c hc b hb]
  have h3 : ℓ.a ∈ ℓ.dom → (∀ c ∈ ℓ.wst ℓ.a, c ∈ ℓ.dom) →
      ((∀ t < H.m, ∃ c < H.N, V.ws V.a c ∧ V.es t V.a c) ↔
        ∀ t : Fin m, ∃ w ∈ ℓ.wst ℓ.a, ℓ.str.Sat (asg ℓ.a w) (χs t)) := by
    intro ha hw
    rw [hH.m, ← hR.a]
    rw [← hR.a] at ha hw
    constructor
    · intro h t
      obtain ⟨c, hcN, hwc, he⟩ := h t t.2
      have hc : c ∈ ℓ.wst V.a := (hR.ws _ ha c).2 ⟨hcN, hwc⟩
      exact ⟨c, hc, (hR.es t _ ha c (hw c hc)).1 he⟩
    · intro h t ht
      obtain ⟨c, hc, hs⟩ := h ⟨t, ht⟩
      obtain ⟨hcN, hwc⟩ := (hR.ws _ ha c).1 hc
      exact ⟨c, hcN, hwc, (hR.es ⟨t, ht⟩ _ ha c (hw c hc)).2 hs⟩
  have hsm : (¬ V.dm 0 ∧ {n | n < H.N ∧ V.dm n}.ncard ≤ H.L) ↔ SmallL H ℓ := by
    unfold SmallL
    rw [show {n | n < H.N ∧ V.dm n} = ℓ.dom from Set.ext fun n => (hd n).symm, and_comm]
    refine and_congr_right fun _ => ?_
    constructor
    · intro h n hn
      obtain ⟨hnN, hnd⟩ := (hd n).1 hn
      refine ⟨Nat.one_le_iff_ne_zero.2 fun e => h (e ▸ hnd), ?_⟩
      rw [hH.N] at hnN
      omega
    · intro h h0
      have := (h 0 ((hd 0).2 ⟨by rw [hH.N]; omega, h0⟩)).1
      omega
  constructor
  · intro hv
    have ha : ℓ.a ∈ ℓ.dom := (hd _).2 ⟨hR.a ▸ hv.aN, hR.a ▸ hv.adm⟩
    have hB' := hB.1 hv.Bsub
    have hW' := hW.1 hv.wsub
    have hl1 := (linOrd_iff hd hR.o1).1 hv.lin1
    have hl2 := (linOrd_iff hd hR.o2).1 hv.lin2
    have hS' := hS.1 hv.succ
    have hE' := hE.1 hv.ev0
    exact ⟨⟨(Set.finite_Iio H.N).subset fun n hn => ((hd n).1 hn).1, ha, hB', hW',
      hWc.1 hv.wcard, hl1, hl2, hE'.1, hE'.2, hS',
      (L2_iff hH hR ha hB' (tp_mem_oneTypes hH.nf hl1 hl2 hS')).1 hv.ext,
      (h3 ha fun c hc => (hW' _ ha hc).1).1 hv.wit⟩, hsm.1 ⟨hv.z0, hv.card⟩⟩
  · rintro ⟨hl, hs⟩
    obtain ⟨hz, hc⟩ := hsm.2 hs
    have ha := hl.a_mem
    obtain ⟨haN, had⟩ := (hd _).1 ha
    exact ⟨hz, hc, hR.a ▸ haN, hR.a ▸ had, hB.2 hl.B_sub, hW.2 hl.wst_sub, hWc.2 hl.wst_card,
      (linOrd_iff hd hR.o1).2 hl.L1_le₁, (linOrd_iff hd hR.o2).2 hl.L1_le₂,
      hE.2 ⟨hl.L1_one, hl.L1_two⟩, hS.2 hl.L1_succ,
      (L2_iff hH hR ha hl.B_sub (tp_mem_oneTypes hH.nf hl.L1_le₁ hl.L1_le₂ hl.L1_succ)).2 hl.L2,
      (h3 ha fun c hc => (hl.wst_sub _ ha hc).1).2 hl.L3⟩

/-- The initial condition, read off a view. -/
theorem init_iff {H : Hd} {occs : List (ℕ × ℕ)} {m : ℕ} {χ : Formula ℕ ℕ}
    {χs : Fin m → Formula ℕ ℕ} {V : View} {ℓ : Line ℕ ℕ ℕ}
    (hR : Rep H occs χ χs V ℓ) (ha : ℓ.a ∈ ℓ.dom) : InitV H V ↔ Initial ℓ := by
  unfold InitV Initial
  have haN : V.a < H.N := hR.a ▸ ((hR.dom _).1 ha).1
  rw [Set.ext_iff, ← hR.a]
  have key : ∀ b, b ∈ ℓ.below ↔ b < H.N ∧ (V.dm b ∧ V.o2 b V.a) :=
    mem_side_iff hR ha .below
  simp only [key, Set.mem_singleton_iff]
  constructor
  · intro h b
    constructor
    · rintro ⟨hb, h'⟩
      exact (h b hb).1 h'
    · rintro rfl
      exact ⟨haN, (h _ haN).2 rfl⟩
  · intro h b hb
    rw [← h b]
    simp [hb]

/-- The final condition, read off a view. -/
theorem final_iff {H : Hd} {occs : List (ℕ × ℕ)} {m : ℕ} {χ : Formula ℕ ℕ}
    {χs : Fin m → Formula ℕ ℕ} {V : View} {ℓ : Line ℕ ℕ ℕ}
    (hR : Rep H occs χ χs V ℓ) (ha : ℓ.a ∈ ℓ.dom) : FinalV H V ↔ Final ℓ := by
  unfold FinalV Final
  rw [Set.eq_empty_iff_forall_notMem]
  have key : ∀ b, b ∈ ℓ.above ↔ b < H.N ∧ inSide V .above b := mem_side_iff hR ha .above
  simp only [key]
  constructor
  · rintro h b ⟨hb, h'⟩
    exact h b hb h'
  · intro h b hb h'
    exact h b ⟨hb, h'⟩

/-- Two structures that agree on a set give its elements the same `1`-types. -/
theorem tp1_eq_of_sameOn {φ : Formula ℕ ℕ} (hc : φ.consts = ∅) {X : Set ℕ}
    {𝔄 𝔅 : Struct ℕ ℕ ℕ} (h : SameOn φ X 𝔄 𝔅) {b : ℕ} (hb : b ∈ X) :
    tp1 O φ 𝔄 b = tp1 O φ 𝔅 b := by
  refine (tp1_eq_iff hc 𝔄 𝔅 b b).2 ⟨fun o ho => h.2 o ho b hb b hb, fun p hp => ?_⟩
  refine h.1 p hp _ (List.length_replicate ..) fun t ht => ?_
  rw [List.eq_of_mem_replicate ht]
  exact hb

/-- (G4) for one side, read off views: the sets `B^{δ,η}` of the line `ℓS` are the extremal
elements, in the line `ℓX`, of its sets `B^{δ,η}` together with the crossing element `a'`. -/
theorem G4_iff {H : Hd} {occs : List (ℕ × ℕ)} {m : ℕ} {χ : Formula ℕ ℕ}
    {χs : Fin m → Formula ℕ ℕ} (hH : HdF H occs χ χs) {VS VX : View} {ℓS ℓX : Line ℕ ℕ ℕ}
    (hRS : Rep H occs χ χs VS ℓS) (hRX : Rep H occs χ χs VX ℓX) (δ : Side) (η : Extreme)
    {aV a' : ℕ} (haV : aV = a') (ha' : a' ∈ ℓX.dom) (hBS : ℓS.B δ η ⊆ ℓS.dom)
    (hBX : ℓX.B δ η ⊆ ℓX.dom)
    (hTS : ∀ b ∈ ℓS.dom, tp1 O (scott χ χs) ℓS.str b ∈ oneTypes O (scott χ χs))
    (hTX : ∀ b ∈ ℓX.dom, tp1 O (scott χ χs) ℓX.str b ∈ oneTypes O (scott χ χs))
    {τ : Set (Atom ℕ ℕ)} (hτ : τ = tp1 O (scott χ χs) ℓX.str a') {D : ℕ → Prop}
    (hD : ∀ b, D b ↔ VX.dm b ∨ VS.dm b) :
    (∀ b < H.N, D b → (VS.B δ η b ↔ (VX.B δ η b ∨ b = aV) ∧
      {c | c < H.N ∧ ((VX.B δ η c ∨ c = aV) ∧ tpEq H VX c VX b) ∧ stv VX.o1 η c b}.ncard <
        H.m + 1) ∧ (VS.B δ η b → tpEq H VS b VX b)) ↔
    ∀ α ∈ oneTypes O (scott χ χs), ℓS.ofType (scott χ χs) α (ℓS.B δ η) =
      ℓX.extreme (m + 1) η (ℓX.ofType (scott χ χs) α (ℓX.B δ η) ∪ {b | b = a' ∧ τ = α}) := by
  subst haV
  have hXsub : ℓX.B δ η ∪ {aV} ⊆ ℓX.dom := by
    rintro b (hb | hb)
    · exact hBX hb
    · rw [hb]
      exact ha'
  have hU : ∀ α, ℓX.ofType (scott χ χs) α (ℓX.B δ η) ∪ {b | b = aV ∧ τ = α} =
      {b | b ∈ ℓX.B δ η ∪ {aV} ∧ tp1 O (scott χ χs) ℓX.str b = α} := by
    intro α
    ext b
    simp only [Line.ofType, Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro (⟨hb, h⟩ | ⟨rfl, h⟩)
      · exact ⟨Or.inl hb, h⟩
      · exact ⟨Or.inr rfl, hτ ▸ h⟩
    · rintro ⟨hb | rfl, h⟩
      · exact Or.inl ⟨hb, h⟩
      · exact Or.inr ⟨rfl, hτ ▸ h⟩
  simp only [hU]
  refine Iff.trans ?_ (extremal_iff (oneTypes O (scott χ χs)) (ℓX.str.ord (.le 1)) (m + 1) η
    (ℓS.B δ η) (ℓX.B δ η ∪ {aV}) (tp1 O (scott χ χs) ℓS.str) (tp1 O (scott χ χs) ℓX.str)
    (fun b hb => hTS b (hBS hb)) (fun b hb => hTX b (hXsub hb))).symm
  rw [hH.m]
  have hmX : ∀ c < H.N, c ∈ ℓX.B δ η ∪ {aV} ↔ VX.B δ η c ∨ c = aV := by
    intro c hcN
    rw [Set.mem_union, hRX.B δ η c, Set.mem_singleton_iff]
    simp only [hcN, true_and]
  have hcnt : ∀ b ∈ ℓX.dom,
      {c | (c ∈ ℓX.B δ η ∪ {aV} ∧ tp1 O (scott χ χs) ℓX.str c = tp1 O (scott χ χs) ℓX.str b) ∧
        stv (ℓX.str.ord (.le 1)) η c b} =
      {c | c < H.N ∧ ((VX.B δ η c ∨ c = aV) ∧ tpEq H VX c VX b) ∧ stv VX.o1 η c b} := by
    intro b hb
    ext c
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨hcX, htp⟩, hst⟩
      have hc := hXsub hcX
      have hcN := ((hRX.dom c).1 hc).1
      exact ⟨hcN, ⟨(hmX c hcN).1 hcX, (tpEq_iff hH hRX hRX hc hb).2 htp⟩,
        (stv_iff hRX hc hb η).2 hst⟩
    · rintro ⟨hcN, ⟨hcX, htp⟩, hst⟩
      have hcX' := (hmX c hcN).2 hcX
      have hc := hXsub hcX'
      exact ⟨⟨hcX', (tpEq_iff hH hRX hRX hc hb).1 htp⟩, (stv_iff hRX hc hb η).1 hst⟩
  have hpt : ∀ b < H.N, ((VS.B δ η b ↔ (VX.B δ η b ∨ b = aV) ∧
      {c | c < H.N ∧ ((VX.B δ η c ∨ c = aV) ∧ tpEq H VX c VX b) ∧ stv VX.o1 η c b}.ncard <
        m + 1) ∧ (VS.B δ η b → tpEq H VS b VX b)) ↔
      ((b ∈ ℓS.B δ η ↔ b ∈ ℓX.B δ η ∪ {aV} ∧
        {c | (c ∈ ℓX.B δ η ∪ {aV} ∧
          tp1 O (scott χ χs) ℓX.str c = tp1 O (scott χ χs) ℓX.str b) ∧
            stv (ℓX.str.ord (.le 1)) η c b}.ncard < m + 1) ∧
        (b ∈ ℓS.B δ η → tp1 O (scott χ χs) ℓS.str b = tp1 O (scott χ χs) ℓX.str b)) := by
    intro b hbN
    have hF : (VS.B δ η b ↔ (VX.B δ η b ∨ b = aV) ∧
        {c | c < H.N ∧ ((VX.B δ η c ∨ c = aV) ∧ tpEq H VX c VX b) ∧
          stv VX.o1 η c b}.ncard < m + 1) ↔
        (b ∈ ℓS.B δ η ↔ b ∈ ℓX.B δ η ∪ {aV} ∧
          {c | (c ∈ ℓX.B δ η ∪ {aV} ∧
            tp1 O (scott χ χs) ℓX.str c = tp1 O (scott χ χs) ℓX.str b) ∧
              stv (ℓX.str.ord (.le 1)) η c b}.ncard < m + 1) := by
      rw [hRS.B δ η b, hmX b hbN]
      simp only [hbN, true_and]
      refine iff_congr Iff.rfl (and_congr_right fun hX => ?_)
      rw [hcnt b (hXsub ((hmX b hbN).2 hX))]
    constructor
    · rintro ⟨f, g⟩
      have f' := hF.1 f
      refine ⟨f', fun hbS => ?_⟩
      have hbX := hXsub (f'.1 hbS).1
      exact (tpEq_iff hH hRS hRX (hBS hbS) hbX).1 (g ((hRS.B δ η b).1 hbS).2)
    · rintro ⟨f', g⟩
      refine ⟨hF.2 f', fun hVS => ?_⟩
      have hbS := (hRS.B δ η b).2 ⟨hbN, hVS⟩
      have hbX := hXsub (f'.1 hbS).1
      exact (tpEq_iff hH hRS hRX (hBS hbS) hbX).2 (g hbS)
  constructor
  · intro h b
    by_cases hb : b < H.N ∧ D b
    · exact (hpt b hb.1).1 (h b hb.1 hb.2)
    · have h1 : b ∉ ℓS.B δ η := fun h' => hb (by
        obtain ⟨hN, hd⟩ := (hRS.dom b).1 (hBS h')
        exact ⟨hN, (hD b).2 (Or.inr hd)⟩)
      have h2 : b ∉ ℓX.B δ η ∪ {aV} := fun h' => hb (by
        obtain ⟨hN, hd⟩ := (hRX.dom b).1 (hXsub h')
        exact ⟨hN, (hD b).2 (Or.inl hd)⟩)
      exact ⟨iff_of_false h1 (fun h' => h2 h'.1), fun h' => absurd h' h1⟩
  · intro h b hbN _
    exact (hpt b hbN).2 (h b)

/-- The gluing rules, read off views. -/
theorem glue_iff {H : Hd} {occs : List (ℕ × ℕ)} {m : ℕ} {χ : Formula ℕ ℕ}
    {χs : Fin m → Formula ℕ ℕ} (hH : HdF H occs χ χs) {V V' : View} {ℓ ℓ' : Line ℕ ℕ ℕ}
    (hR : Rep H occs χ χs V ℓ) (hR' : Rep H occs χ χs V' ℓ')
    (hl : IsProcessingLine χ χs ℓ) (hl' : IsProcessingLine χ χs ℓ') :
    GlueV H V V' ↔ Glue χ χs ℓ ℓ' := by
  have ha := hl.a_mem
  have ha' := hl'.a_mem
  have haN : ℓ.a < H.N := ((hR.dom _).1 ha).1
  have ha'N : ℓ'.a < H.N := ((hR'.dom _).1 ha').1
  have hdI : ∀ n, n ∈ ℓ.dom ∩ ℓ'.dom ↔ n < H.N ∧ (V.dm n ∧ V'.dm n) := by
    intro n
    rw [Set.mem_inter_iff, hR.dom, hR'.dom]
    tauto
  have hT := tp_mem_oneTypes hH.nf hl.L1_le₁ hl.L1_le₂ hl.L1_succ
  have hT' := tp_mem_oneTypes hH.nf hl'.L1_le₁ hl'.L1_le₂ hl'.L1_succ
  have hmem : (V.dm V'.a ∧ V'.dm V.a) ↔
      (ℓ.a ∈ ℓ.dom ∩ ℓ'.dom ∧ ℓ'.a ∈ ℓ.dom ∩ ℓ'.dom) := by
    rw [hR.a, hR'.a]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨ha, (hR'.dom _).2 ⟨haN, h2⟩⟩, ⟨(hR.dom _).2 ⟨ha'N, h1⟩, ha'⟩⟩
    · rintro ⟨⟨_, h2⟩, ⟨h1, _⟩⟩
      exact ⟨((hR.dom _).1 h1).2, ((hR'.dom _).1 h2).2⟩
  have hsucc : ℓ'.a ∈ ℓ.dom → ℓ.a ∈ ℓ'.dom → ((V.s2 V.a V'.a ∧ V'.s2 V.a V'.a) ↔
      (ℓ.str.ord (.succ 2) ℓ.a ℓ'.a ∧ ℓ'.str.ord (.succ 2) ℓ.a ℓ'.a)) := by
    intro h1 h2
    rw [hR.a, hR'.a, hR.s2 _ ha _ h1, hR'.s2 _ h2 _ ha']
  have hsame : (∀ b < H.N, ∀ c < H.N, (V.dm b ∧ V'.dm b) → (V.dm c ∧ V'.dm c) →
      ((V.o1 b c ↔ V'.o1 b c) ∧ (V.o2 b c ↔ V'.o2 b c) ∧ (V.s2 b c ↔ V'.s2 b c)) ∧
        ∀ j < H.K0, H.fst j → (V.r j b c ↔ V'.r j b c)) ↔
      SameOn (scott χ χs) (ℓ.dom ∩ ℓ'.dom) ℓ.str ℓ'.str := by
    constructor
    · intro h
      refine ⟨fun p hp ts hlen hts => ?_, fun o ho b hb c hc => ?_⟩
      · obtain ⟨j, hj, hf, hg⟩ := exists_fst hH hp
        rcases hH.nf.2.2.2.2 p hp with h1 | h1
        · obtain ⟨b, rfl⟩ := List.length_eq_one_iff.1 (hlen.trans h1)
          have hb := hts b (by simp)
          obtain ⟨hbN, hbd⟩ := (hdI b).1 hb
          have := (h b hbN b hbN hbd hbd).2 j hj hf
          rw [hR.r j hj hf b hb.1 b hb.1, hR'.r j hj hf b hb.2 b hb.2, hg] at this
          simpa [relOcc, h1] using this
        · obtain ⟨b, c, rfl⟩ := List.length_eq_two.1 (hlen.trans h1)
          have hb := hts b (by simp)
          have hc := hts c (by simp)
          obtain ⟨hbN, hbd⟩ := (hdI b).1 hb
          obtain ⟨hcN, hcd⟩ := (hdI c).1 hc
          have := (h b hbN c hcN hbd hcd).2 j hj hf
          rw [hR.r j hj hf b hb.1 c hc.1, hR'.r j hj hf b hb.2 c hc.2, hg] at this
          simpa [relOcc, h1] using this
      · obtain ⟨hbN, hbd⟩ := (hdI b).1 hb
        obtain ⟨hcN, hcd⟩ := (hdI c).1 hc
        have := (h b hbN c hcN hbd hcd).1
        simp only [O, Set.mem_insert_iff, Set.mem_singleton_iff] at ho
        rcases ho with rfl | rfl | rfl
        · rw [← hR.o1 b hb.1 c hc.1, ← hR'.o1 b hb.2 c hc.2]
          exact this.1
        · rw [← hR.o2 b hb.1 c hc.1, ← hR'.o2 b hb.2 c hc.2]
          exact this.2.1
        · rw [← hR.s2 b hb.1 c hc.1, ← hR'.s2 b hb.2 c hc.2]
          exact this.2.2
    · rintro ⟨hrel, hord⟩ b hbN c hcN hbd hcd
      have hb := (hdI b).2 ⟨hbN, hbd⟩
      have hc := (hdI c).2 ⟨hcN, hcd⟩
      refine ⟨⟨?_, ?_, ?_⟩, fun j hj hf => ?_⟩
      · rw [hR.o1 b hb.1 c hc.1, hR'.o1 b hb.2 c hc.2]
        exact hord _ (by simp [O]) b hb c hc
      · rw [hR.o2 b hb.1 c hc.1, hR'.o2 b hb.2 c hc.2]
        exact hord _ (by simp [O]) b hb c hc
      · rw [hR.s2 b hb.1 c hc.1, hR'.s2 b hb.2 c hc.2]
        exact hord _ (by simp [O]) b hb c hc
      · rw [hR.r j hj hf b hb.1 c hc.1, hR'.r j hj hf b hb.2 c hc.2]
        unfold relOcc
        refine hrel _ (occ_mem_preds hH hj) _ ?_ fun t ht => ?_
        · rcases arity_occ hH hj with h1 | h1 <;> rw [h1] <;> rfl
        · have : t = b ∨ t = c := by
            split_ifs at ht <;> simp at ht <;> tauto
          rcases this with rfl | rfl <;> assumption
  have hwst : (∀ b < H.N, (V.dm b ∧ V'.dm b) → ∀ c < H.N,
      (V.ws b c ∧ V'.dm c ↔ V'.ws b c ∧ V.dm c)) ↔
      ∀ b ∈ ℓ.dom ∩ ℓ'.dom, ℓ.wst b ∩ ℓ'.dom = ℓ'.wst b ∩ ℓ.dom := by
    refine forall_dom_iff hdI fun b hb => ?_
    have hc : ∀ c, (c ∈ ℓ.wst b ∩ ℓ'.dom ↔ c ∈ ℓ'.wst b ∩ ℓ.dom) ↔
        (c < H.N → (V.ws b c ∧ V'.dm c ↔ V'.ws b c ∧ V.dm c)) := by
      intro c
      rw [Set.mem_inter_iff, Set.mem_inter_iff, hR.ws b hb.1 c, hR'.ws b hb.2 c, hR.dom,
        hR'.dom]
      by_cases hcN : c < H.N <;> simp [hcN]
    rw [Set.ext_iff]
    simp only [hc]
  have k := mem_side_iff hR ha
  have k' := mem_side_iff hR' ha'
  have habove : (∀ b < H.N, (V.dm b ∧ (V.o2 V.a b ∧ ¬ V.o2 b V.a)) ∧ b ≠ V'.a →
      V'.dm b ∧ (V'.o2 V'.a b ∧ ¬ V'.o2 b V'.a)) ↔ ℓ.above \ {ℓ'.a} ⊆ ℓ'.above := by
    constructor
    · rintro h b ⟨hb, hne⟩
      obtain ⟨hbN, hi⟩ := (k .above b).1 hb
      exact (k' .above b).2 ⟨hbN, h b hbN ⟨hi, by rw [hR'.a]; exact hne⟩⟩
    · rintro h b hbN ⟨hi, hne⟩
      exact ((k' .above b).1 (h ⟨(k .above b).2 ⟨hbN, hi⟩, by rw [← hR'.a]; exact hne⟩)).2
  have hbelow : (∀ b < H.N, (V'.dm b ∧ V'.o2 b V'.a) ∧ b ≠ V'.a → V.dm b ∧ V.o2 b V.a) ↔
      ℓ'.below \ {ℓ'.a} ⊆ ℓ.below := by
    constructor
    · rintro h b ⟨hb, hne⟩
      obtain ⟨hbN, hi⟩ := (k' .below b).1 hb
      exact (k .below b).2 ⟨hbN, h b hbN ⟨hi, by rw [hR'.a]; exact hne⟩⟩
    · rintro h b hbN ⟨hi, hne⟩
      exact ((k .below b).1 (h ⟨(k' .below b).2 ⟨hbN, hi⟩, by rw [← hR'.a]; exact hne⟩)).2
  constructor
  · intro g
    have hm := hmem.1 g.mem
    have hs := hsame.1 g.same
    exact ⟨hm, (hsucc hm.2.1 hm.1.2).1 g.succ, hs, hwst.1 g.wst, habove.1 g.above,
      hbelow.1 g.below,
      fun α hα η => (G4_iff hH hR' hR .below η hR'.a hm.2.1 (hl'.B_sub _ _) (hl.B_sub _ _)
        hT' hT rfl (D := fun b => V.dm b ∨ V'.dm b) (fun _ => Iff.rfl)).1 (g.g4b η) α hα,
      fun α hα η => (G4_iff hH hR hR' .above η hR'.a ha' (hl.B_sub _ _) (hl'.B_sub _ _)
        hT hT' (tp1_eq_of_sameOn hH.nf.2.2.2.1 hs hm.2)
        (D := fun b => V.dm b ∨ V'.dm b) (fun _ => or_comm)).1 (g.g4a η) α hα⟩
  · intro g
    have hm := g.G1_mem
    exact ⟨hmem.2 hm, (hsucc hm.2.1 hm.1.2).2 g.G1_succ, hsame.2 g.G2_same, hwst.2 g.G2_wst,
      habove.2 g.G3_above, hbelow.2 g.G3_below,
      fun η => (G4_iff hH hR' hR .below η hR'.a hm.2.1 (hl'.B_sub _ _) (hl.B_sub _ _)
        hT' hT rfl (D := fun b => V.dm b ∨ V'.dm b) (fun _ => Iff.rfl)).2
          fun α hα => g.G4_below α hα η,
      fun η => (G4_iff hH hR hR' .above η hR'.a ha' (hl.B_sub _ _) (hl'.B_sub _ _)
        hT hT' (tp1_eq_of_sameOn hH.nf.2.2.2.1 g.G2_same hm.2)
        (D := fun b => V.dm b ∨ V'.dm b) (fun _ => or_comm)).2
          fun α hα => g.G4_above α hα η⟩

/-! ### Values that do not change in larger environments -/

/-- `w` has the value `W` in the environment `xs` and in every larger one. -/
def WAt (w : Ex) (xs : List Word) (W : Word) : Prop := ∀ ys, ev w (enc (xs ++ ys)) = W

/-- `e` has the number `n` in the environment `xs` and in every larger one. -/
def NAt (e : Ex) (xs : List Word) (n : ℕ) : Prop := ∀ ys, nv e (enc (xs ++ ys)) = n

/-- A value in an environment stays in a larger one. -/
theorem WAt.ext {w : Ex} {xs : List Word} {W : Word} (h : WAt w xs W) (ys : List Word) :
    WAt w (xs ++ ys) W := fun zs => by rw [List.append_assoc]; exact h _

/-- A number in an environment stays in a larger one. -/
theorem NAt.ext {e : Ex} {xs : List Word} {n : ℕ} (h : NAt e xs n) (ys : List Word) :
    NAt e (xs ++ ys) n := fun zs => by rw [List.append_assoc]; exact h _

/-- A variable of the environment. -/
theorem WAt_var {xs : List Word} {i : ℕ} (hi : i < xs.length) :
    WAt (.var i) xs (xs.getD i []) := fun ys => by
  rw [ev_var]
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

/-- The last variable of the environment, a loop variable. -/
theorem NAt_loop (xs : List Word) (k : ℕ) :
    NAt (.var xs.length) (xs ++ [List.replicate k true]) k := fun ys => by
  have := WAt_var (xs := xs ++ [List.replicate k true]) (i := xs.length) (by simp) ys
  simp only [nv, this]
  simp

/-- A number from a value. -/
theorem NAt_of_WAt {e : Ex} {xs : List Word} {W : Word} (h : WAt e xs W) :
    NAt e xs W.length := fun ys => by rw [nv, h]

/-- An expression applied to a value. -/
theorem WAt_app {f : Word → Word} {hf : PolyTime f} {a : Ex} {xs : List Word} {W : Word}
    (h : WAt a xs W) : WAt (.app f hf a) xs (f W) := fun ys => by rw [ev_app, h]

/-- A pair of values. -/
theorem WAt_pr {a b : Ex} {xs : List Word} {A B : Word} (ha : WAt a xs A) (hb : WAt b xs B) :
    WAt (.pr a b) xs (pair A B) := fun ys => by rw [ev_pr, ha, hb]

/-- A literal. -/
theorem WAt_lit (w : Word) (xs : List Word) : WAt (.lit w) xs w := fun _ => rfl

/-- A constant number. -/
theorem NAt_num (k : ℕ) (xs : List Word) : NAt (num k) xs k := fun _ => nv_num k

/-- A sum. -/
theorem NAt_add {a b : Ex} {xs : List Word} {m n : ℕ} (ha : NAt a xs m) (hb : NAt b xs n) :
    NAt (add a b) xs (m + n) := fun ys => by rw [nv_add, ha, hb]

/-- A product. -/
theorem NAt_mul {a b : Ex} {xs : List Word} {m n : ℕ} (ha : NAt a xs m) (hb : NAt b xs n) :
    NAt (.mul a b) xs (m * n) := fun ys => by rw [nv_mul, ha, hb]

/-- A choice between two numbers. -/
theorem NAt_ite {c a b : Ex} {xs : List Word} {m n : ℕ} {P : Prop}
    (hc : ∀ ys, (Tr c (enc (xs ++ ys)) ↔ P))
    [Decidable P] (ha : NAt a xs m) (hb : NAt b xs n) :
    NAt (.ite c a b) xs (if P then m else n) := fun ys => by
  have h := hc ys
  simp only [nv, ev_ite]
  by_cases hp : P
  · have : ev c (enc (xs ++ ys)) = [true] := h.2 hp
    rw [if_pos this, if_pos hp]; exact ha ys
  · have : ¬ ev c (enc (xs ++ ys)) = [true] := fun h' => hp (h.1 h')
    rw [if_neg this, if_neg hp]; exact hb ys

/-! ### The parts of a line word: the input and the memory -/

/-- The memory of a line word `pair v c`. -/
def cOf (W : Word) : Word := pairSnd W

/-- The guessed run stored in the memory. -/
def yOf (W : Word) : Word := pairFst (pairSnd W)

/-- The word whose length is the number of `1`-types. -/
def AOf (W : Word) : Word := pairFst (pairSnd (pairSnd W))

/-- The word whose length is the distinguished element. -/
def aOf (W : Word) : Word := pairFst (pairSnd (pairSnd (pairSnd W)))

/-- The bits of the line. -/
def DOf (W : Word) : Word := pairSnd (pairSnd (pairSnd (pairSnd W)))

/-- The output of the procedure on the input and the stored run. -/
def uOf (T : Procedure) (W : Word) : Word := T.compute (pair (pairFst W) (yOf W))

/-- The number of existential conjuncts. -/
def mOf (T : Procedure) (W : Word) : ℕ := numEx (dec (uOf T W))

/-- The number of occurrences of predicates. -/
def K0Of (T : Procedure) (W : Word) : ℕ := ((dec (uOf T W)).filter isRelTok).length

/-- The bound `L`, from `m` and the number of `1`-types. -/
def LOf (T : Procedure) (W : Word) : ℕ :=
  3 + mOf T W + 4 * (mOf T W + 1) * (AOf W).length +
    2 * (mOf T W + 1) * (AOf W).length * (2 * mOf T W * (mOf T W + 1) * (AOf W).length + 1)

/-- The number of names. -/
def NOf (T : Procedure) (W : Word) : ℕ := 2 * LOf T W + 1

/-- The width of a key. -/
def WkOf (T : Procedure) (W : Word) : ℕ := 2 * (uOf T W).length + 1

/-- The key of the `j`-th occurrence of a predicate. -/
def keyAt (T : Procedure) (W : Word) (j : ℕ) : Word :=
  ((ksW (uOf T W)).drop (j * WkOf T W)).take (WkOf T W)

/-- A bit of the line. -/
def bitD (W : Word) (i : ℕ) : Prop := (DOf W).getD i false = true

/-- The bit `f` of the pair `(b, c)`. -/
def pb (T : Procedure) (W : Word) (b c f : ℕ) : Prop :=
  bitD W (5 * NOf T W + ((b * NOf T W + c) * (4 + K0Of T W) + f))

/-- The `j`-th occurrence has two terms. -/
def binOf (T : Procedure) (W : Word) (j : ℕ) : Prop := (keyAt T W j).getD 0 false = true

/-- Whether an occurrence has two terms is decidable. -/
instance (T : Procedure) (W : Word) (j : ℕ) : Decidable (binOf T W j) :=
  inferInstanceAs (Decidable (_ = _))

/-- The code of the `i`-th core: `χ` for `0`, `χᵢ` for `i ≥ 1`. -/
def coreWd (T : Procedure) (W : Word) (i : ℕ) : Word :=
  coreW (sW (pair (List.replicate i true) (uOf T W)))

/-- The context of the evaluation at the pair `(b, c)`. -/
def ctxW (W : Word) (b c : ℕ) : Word :=
  pair (List.replicate b true) (pair (List.replicate c true) W)

/-- The bits of the sets `B^{δ,η}` after the bit of the domain. -/
def offB : Side → Extreme → ℕ
  | .below, .min => 1
  | .below, .max => 2
  | .above, .min => 3
  | .above, .max => 4

/-! ### Polynomial time of the parts -/

/-- The output of the procedure is computable in polynomial time. -/
theorem polyTime_uOf (T : Procedure) : PolyTime (uOf T) :=
  polyTime_comp (polyTime_pair polyTime_pairFst
    (polyTime_comp polyTime_pairSnd polyTime_pairFst)) T.polyTime

/-- The guessed run is computable in polynomial time. -/
theorem polyTime_yOf : PolyTime yOf := polyTime_comp polyTime_pairSnd polyTime_pairFst

/-- The memory is computable in polynomial time. -/
theorem polyTime_cOf : PolyTime cOf := polyTime_pairSnd

/-- The word of the types is computable in polynomial time. -/
theorem polyTime_AOf : PolyTime AOf :=
  polyTime_comp (polyTime_comp polyTime_pairSnd polyTime_pairSnd) polyTime_pairFst

/-- The word of the distinguished element is computable in polynomial time. -/
theorem polyTime_aOf : PolyTime aOf :=
  polyTime_comp (polyTime_comp (polyTime_comp polyTime_pairSnd polyTime_pairSnd)
    polyTime_pairSnd) polyTime_pairFst

/-- The bits of the line are computable in polynomial time. -/
theorem polyTime_DOf : PolyTime DOf :=
  polyTime_comp (polyTime_comp (polyTime_comp polyTime_pairSnd polyTime_pairSnd)
    polyTime_pairSnd) polyTime_pairSnd

/-- The number of existential conjuncts, in unary. -/
theorem polyTime_mW (T : Procedure) : PolyTime (fun W => numExW (uOf T W)) :=
  polyTime_of_eq (polyTime_comp (polyTime_uOf T) polyTime_numExW) fun _ => rfl

/-- The number of occurrences, in unary. -/
def k0W (u : Word) : Word := ((dec u).filter isRelTok).map (fun _ => true)

/-- The number of occurrences is computable in polynomial time. -/
theorem polyTime_k0W (T : Procedure) : PolyTime (fun W => k0W (uOf T W)) := by
  have h : PolyTime k0W :=
    polyTime_of_eq (polyTime_comp (polyTime_comp pt_dec (polyTime_filter isRelTok))
      (polyTime_map (fun _ => true))) fun _ => rfl
  exact polyTime_of_eq (polyTime_comp (polyTime_uOf T) h) fun _ => rfl

/-- The keys are computable in polynomial time. -/
theorem polyTime_ksU (T : Procedure) : PolyTime (fun W => ksW (uOf T W)) :=
  polyTime_of_eq (polyTime_comp (polyTime_uOf T) polyTime_ksW) fun _ => rfl

/-! ### Expressions of the parts of a line word -/

/-- The output of the procedure. -/
def eU (T : Procedure) (w : Ex) : Ex := .app (uOf T) (polyTime_uOf T) w
/-- The guessed run. -/
def eY (w : Ex) : Ex := .app yOf polyTime_yOf w
/-- The memory. -/
def eC (w : Ex) : Ex := .app cOf polyTime_cOf w
/-- The word of the types. -/
def eA (w : Ex) : Ex := .app AOf polyTime_AOf w
/-- The distinguished element. -/
def ea (w : Ex) : Ex := .app aOf polyTime_aOf w
/-- The bits of the line. -/
def eD (w : Ex) : Ex := .app DOf polyTime_DOf w
/-- The number `m`. -/
def eM (T : Procedure) (w : Ex) : Ex := .app (fun W => numExW (uOf T W)) (polyTime_mW T) w
/-- The number of occurrences. -/
def eK0 (T : Procedure) (w : Ex) : Ex := .app (fun W => k0W (uOf T W)) (polyTime_k0W T) w
/-- The keys. -/
def eKS (T : Procedure) (w : Ex) : Ex := .app (fun W => ksW (uOf T W)) (polyTime_ksU T) w
/-- The bound `L`. -/
def eL (T : Procedure) (w : Ex) : Ex :=
  add (num 3) (add (eM T w) (add (.mul (num 4) (.mul (add (eM T w) (num 1)) (eA w)))
    (.mul (.mul (num 2) (.mul (add (eM T w) (num 1)) (eA w)))
      (add (.mul (num 2) (.mul (eM T w) (.mul (add (eM T w) (num 1)) (eA w)))) (num 1)))))
/-- The number of names. -/
def eN (T : Procedure) (w : Ex) : Ex := add (.mul (num 2) (eL T w)) (num 1)
/-- The width of a key. -/
def eWk (T : Procedure) (w : Ex) : Ex := add (.mul (num 2) (eU T w)) (num 1)
/-- A bit of the line. -/
def eBit (w i : Ex) : Ex := .getD (eD w) i
/-- The bit `f` of the pair `(b, c)`. -/
def ePb (T : Procedure) (w b c f : Ex) : Ex :=
  eBit w (add (.mul (num 5) (eN T w))
    (add (.mul (add (.mul b (eN T w)) c) (add (num 4) (eK0 T w))) f))
/-- The key of the `j`-th occurrence. -/
def eKey (T : Procedure) (w j : Ex) : Ex := .take (.drop (eKS T w) (.mul j (eWk T w))) (eWk T w)
/-- The `j`-th occurrence has two terms. -/
def eBin (T : Procedure) (w j : Ex) : Ex := .getD (eKey T w j) (num 0)
/-- The bit of the `j`-th occurrence at `(b, c)`. -/
def eR (T : Procedure) (w j b c : Ex) : Ex := ePb T w b (.ite (eBin T w j) c b) (add (num 4) j)
/-- The `j`-th occurrence is the first of its predicate; `d` is the depth of the environment. -/
def eFst (T : Procedure) (w j : Ex) (d : ℕ) : Ex :=
  ball j (bnot (.eqw (eKey T w (.var d)) (eKey T w j)))

/-! ### Values of the expressions of the parts -/

section
variable {T : Procedure} {w : Ex} {xs : List Word} {W : Word}

/-- The value of the output. -/
theorem WAt_eU (h : WAt w xs W) : WAt (eU T w) xs (uOf T W) := WAt_app h
/-- The value of the run. -/
theorem WAt_eY (h : WAt w xs W) : WAt (eY w) xs (yOf W) := WAt_app h
/-- The value of the memory. -/
theorem WAt_eC (h : WAt w xs W) : WAt (eC w) xs (cOf W) := WAt_app h
/-- The value of the word of the types. -/
theorem WAt_eA (h : WAt w xs W) : WAt (eA w) xs (AOf W) := WAt_app h
/-- The value of the word of the distinguished element. -/
theorem WAt_ea (h : WAt w xs W) : WAt (ea w) xs (aOf W) := WAt_app h
/-- The value of the bits. -/
theorem WAt_eD (h : WAt w xs W) : WAt (eD w) xs (DOf W) := WAt_app h
/-- The value of the keys. -/
theorem WAt_eKS (h : WAt w xs W) : WAt (eKS T w) xs (ksW (uOf T W)) := WAt_app h

/-- The number `m`. -/
theorem NAt_eM (h : WAt w xs W) : NAt (eM T w) xs (mOf T W) := fun ys => by
  rw [nv, eM, ev_app, h]
  simp [numExW, mOf, numEx]

/-- The number of occurrences. -/
theorem NAt_eK0 (h : WAt w xs W) : NAt (eK0 T w) xs (K0Of T W) := fun ys => by
  rw [nv, eK0, ev_app, h]
  simp [k0W, K0Of]

/-- The bound `L`. -/
theorem NAt_eL (h : WAt w xs W) : NAt (eL T w) xs (LOf T W) := by
  have hm := NAt_eM (T := T) h
  have hA := NAt_of_WAt (WAt_eA h)
  have := NAt_add (NAt_num 3 xs) (NAt_add hm (NAt_add (NAt_mul (NAt_num 4 xs)
    (NAt_mul (NAt_add hm (NAt_num 1 xs)) hA)) (NAt_mul (NAt_mul (NAt_num 2 xs)
      (NAt_mul (NAt_add hm (NAt_num 1 xs)) hA)) (NAt_add (NAt_mul (NAt_num 2 xs)
        (NAt_mul hm (NAt_mul (NAt_add hm (NAt_num 1 xs)) hA))) (NAt_num 1 xs)))))
  intro ys
  rw [eL, this ys, LOf]
  ring

/-- The number of names. -/
theorem NAt_eN (h : WAt w xs W) : NAt (eN T w) xs (NOf T W) := by
  have := NAt_add (NAt_mul (NAt_num 2 xs) (NAt_eL (T := T) h)) (NAt_num 1 xs)
  exact fun ys => by rw [eN, this ys, NOf]

/-- The width of a key. -/
theorem NAt_eWk (h : WAt w xs W) : NAt (eWk T w) xs (WkOf T W) := by
  have := NAt_add (NAt_mul (NAt_num 2 xs) (NAt_of_WAt (WAt_eU (T := T) h))) (NAt_num 1 xs)
  exact fun ys => by rw [eWk, this ys, WkOf]

/-- A bit of the line. -/
theorem tr_eBit (h : WAt w xs W) {i : Ex} {n : ℕ} (hi : NAt i xs n) (ys : List Word) :
    Tr (eBit w i) (enc (xs ++ ys)) ↔ bitD W n := by
  rw [eBit, tr_getD, WAt_eD h ys, hi ys, bitD]

/-- The bit `f` of a pair. -/
theorem tr_ePb (h : WAt w xs W) {b c f : Ex} {nb nc nf : ℕ} (hb : NAt b xs nb)
    (hc : NAt c xs nc) (hf : NAt f xs nf) (ys : List Word) :
    Tr (ePb T w b c f) (enc (xs ++ ys)) ↔ pb T W nb nc nf := by
  have hN := NAt_eN (T := T) h
  rw [ePb]
  exact tr_eBit h (NAt_add (NAt_mul (NAt_num 5 xs) hN) (NAt_add (NAt_mul (NAt_add
    (NAt_mul hb hN) hc) (NAt_add (NAt_num 4 xs) (NAt_eK0 (T := T) h))) hf)) ys

/-- The key of an occurrence. -/
theorem WAt_eKey (h : WAt w xs W) {j : Ex} {n : ℕ} (hj : NAt j xs n) :
    WAt (eKey T w j) xs (keyAt T W n) := fun ys => by
  rw [eKey, ev_take, ev_drop, WAt_eKS h ys, nv_mul, hj ys, NAt_eWk h ys, keyAt]

/-- Whether an occurrence has two terms. -/
theorem tr_eBin (h : WAt w xs W) {j : Ex} {n : ℕ} (hj : NAt j xs n) (ys : List Word) :
    Tr (eBin T w j) (enc (xs ++ ys)) ↔ binOf T W n := by
  rw [eBin, tr_getD, WAt_eKey h hj ys, NAt_num 0 xs ys, binOf]

/-- The bit of an occurrence at a pair. -/
theorem tr_eR (h : WAt w xs W) {j b c : Ex} {nj nb nc : ℕ} (hj : NAt j xs nj)
    (hb : NAt b xs nb) (hc : NAt c xs nc) (ys : List Word) :
    Tr (eR T w j b c) (enc (xs ++ ys)) ↔
      pb T W nb (if binOf T W nj then nc else nb) (4 + nj) :=
  tr_ePb h hb (NAt_ite (tr_eBin h hj) hc hb) (NAt_add (NAt_num 4 xs) hj) ys

/-- The first occurrences, at the depth of the environment. -/
theorem tr_eFst (h : WAt w xs W) {j : Ex} {n : ℕ} (hj : NAt j xs n) :
    Tr (eFst T w j xs.length) (enc xs) ↔ ∀ j' < n, keyAt T W j' ≠ keyAt T W n := by
  rw [eFst, tr_ball, ← List.append_nil xs, hj [], List.append_nil]
  refine forall₂_congr fun k _ => ?_
  rw [tr_bnot, tr_eqw, ← List.append_nil (xs ++ _), WAt_eKey (h.ext _) (NAt_loop xs k) [],
    WAt_eKey (h.ext _) (hj.ext _) []]

end

/-! ### The key of an atom, with the bound given by an expression -/

/-- The key of the atom whose tail is kept, with the length of `bw` as the bound. -/
def keyEW (bw : Ex) : Ex :=
  .cat (beqn (.app nvarsW polyTime_nvarsW (.var 0)) (num 2))
    (.take (.cat (.app digPairsW polyTime_digPairsW (.var 0)) (.loop bw (.lit [false, false])))
      (.cat bw bw))

/-- The key of an atom whose terms are variables. -/
theorem ev_keyEW (bw : Ex) (P : ℕ) (ts : List (Term ℕ)) (h : ∀ t ∈ ts, ∃ v, t = Term.var v)
    (rest : List Word) :
    ev (keyEW bw) (enc ((atomTail (.rel P ts)).flatMap Token.bits :: rest)) =
      kwM (ev bw (enc ((atomTail (.rel P ts)).flatMap Token.bits :: rest))).length
        (P, ts.length) := by
  obtain ⟨vs, rfl⟩ := terms_vars ts h
  have hv : varsOf (atomTail (.rel P (vs.map Term.var))) = vs := by
    rw [atomTail, varsOf_numTokens]
    simp only [varsOf, List.filterMap_append] at *
    have := varsOf_vars vs
    simp only [varsOf] at this
    simp [this, tokVar]
  have hd : digitsOf (atomTail (.rel P (vs.map Term.var))) = Nat.bits P := by
    rw [atomTail, digitsOf_numTokens]
  simp only [keyEW, ev_cat, ev_beqn, ev_take, ev_app, ev_var, ev_loop, ev_lit, nv,
    nvarsW, digPairsW, flatMap_range_zeros]
  simp [kwM, padKey, List.length_map, two_mul, hv, hd, num, dec_bits]

/-! ### The evaluation of the cores at a pair -/

/-- The line word in the context of the evaluation. -/
def eWc : Ex :=
  .app (fun x => pairSnd (pairSnd x)) (polyTime_pairSnd_comp polyTime_pairSnd) (.var 1)

/-- The first name in the context. -/
def eBc : Ex := .app pairFst polyTime_pairFst (.var 1)

/-- The second name in the context. -/
def eCc : Ex :=
  .app (fun x => pairFst (pairSnd x)) (polyTime_pairFst_comp polyTime_pairSnd) (.var 1)

/-- The name of the first variable of the kept tokens. -/
def eI1 : Ex := .ite (.app isY1W polyTime_isY1W (.var 0)) eCc eBc

/-- The name of the second variable of the kept tokens. -/
def eI2 : Ex := .ite (.app isY2W polyTime_isY2W (.var 0)) eCc eBc

/-- The conditions of the atoms: equality of the names, the bits of the orders and the
successor, and for a predicate the bit of its first occurrence. -/
def cE (T : Procedure) : Token → Ex
  | .eq => beqn eI1 eI2
  | .le => .ite (.app isOneW polyTime_isOneW (.var 0)) (ePb T eWc eI1 eI2 (num 0))
      (ePb T eWc eI1 eI2 (num 1))
  | .succ => ePb T eWc eI1 eI2 (num 2)
  | .rel => bany (eK0 T eWc) (band (eFst T eWc (.var 3) 4)
      (band (.eqw (eKey T eWc (.var 3)) (keyEW (eU T eWc))) (eR T eWc (.var 3) eI1 eI2)))
  | _ => tt

/-- The evaluation is computable in polynomial time. -/
theorem polyTime_runE (T : Procedure) : PolyTime (runW (evG (cE T))) :=
  polyTime_runW _ 1 (length_evG _)

/-- The core of a number and an output is computable in polynomial time. -/
theorem polyTime_coreSW : PolyTime (fun x => coreW (sW x)) :=
  polyTime_of_eq (polyTime_comp polyTime_sW polyTime_coreW) fun _ => rfl

/-- The truth of the `i`-th core at the pair `(b, c)`. -/
def evalAt (T : Procedure) (W : Word) (i b c : ℕ) : Prop :=
  runW (evG (cE T)) (pair (coreWd T W i) (ctxW W b c)) = [true]

/-- The expression of the truth of a core at a pair. -/
def eEv (T : Procedure) (w i b c : Ex) : Ex :=
  .eqw (.app (runW (evG (cE T))) (polyTime_runE T)
    (.pr (.app (fun x => coreW (sW x)) polyTime_coreSW (.pr i (eU T w))) (.pr b (.pr c w))))
    (.lit [true])

/-- The value of the truth of a core at a pair. -/
theorem tr_eEv {T : Procedure} {w i b c : Ex} {xs : List Word} {W : Word} (hw : WAt w xs W)
    {ni nb nc : ℕ} (hi : WAt i xs (List.replicate ni true))
    (hb : WAt b xs (List.replicate nb true)) (hc : WAt c xs (List.replicate nc true))
    (ys : List Word) : Tr (eEv T w i b c) (enc (xs ++ ys)) ↔ evalAt T W ni nb nc := by
  simp only [eEv, tr_eqw, ev_app, ev_pr, ev_lit, hi ys, hb ys, hc ys, hw ys, WAt_eU hw ys]
  rfl

/-- The header read off a line word. -/
def bitsHd (T : Procedure) (W : Word) : Hd :=
  ⟨NOf T W, mOf T W, LOf T W, K0Of T W, fun j => ∀ j' < j, keyAt T W j' ≠ keyAt T W j⟩

/-- The view read off a line word. -/
def bitsView (T : Procedure) (W : Word) : View where
  a := (aOf W).length
  dm n := bitD W (5 * n)
  B δ η n := bitD W (5 * n + offB δ η)
  ws b c := pb T W b c 3
  o1 b c := pb T W b c 0
  o2 b c := pb T W b c 1
  s2 b c := pb T W b c 2
  r j b c := pb T W b (if binOf T W j then c else b) (4 + j)
  e0 b c := evalAt T W 0 b c
  es t b c := evalAt T W (t + 1) b c

/-- The condition of a predicate in the evaluation: its first occurrence with the same key
holds at the names of the variables. -/
def RelCond (T : Procedure) (W : Word) (b c P : ℕ) (vs : List Var) : Prop :=
  ∃ j < K0Of T W, (∀ j' < j, keyAt T W j' ≠ keyAt T W j) ∧
    keyAt T W j = kwM (uOf T W).length (P, vs.length) ∧
    pb T W (if vs.head? = some .y then c else b)
      (if binOf T W j then (if vs.tail.head? = some .y then c else b)
        else (if vs.head? = some .y then c else b)) (4 + j)

/-- A quantifier-free formula has no counting quantifiers. -/
theorem countingFree_of_qf {φ : Formula ℕ ℕ} (h : φ.QuantifierFree) : φ.CountingFree := by
  induction φ with
  | verum => trivial
  | atom _ => trivial
  | neg φ ih => exact ih h
  | and φ ψ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | or φ ψ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | ex _ _ _ => exact absurd h id
  | all _ _ _ => exact absurd h id
  | exGe _ _ _ _ => exact absurd h id

/-- The reading of a word whose tokens are those of a formula. -/
theorem runW_tokens (g : Token → Ex) (X z : Word) (φ : Formula ℕ ℕ) (hX : dec X = tokens φ)
    (hc : φ.CountingFree) (hv : VarTerms φ) : runW g (pair X z) = Gv g z φ [] := by
  have h := fold_Gv g z φ hc hv []
  simp only [List.map_nil] at h
  rw [runW, pairFst_pair, pairSnd_pair, hX, h, rights_map_inr]

/-- The values in the environment of an atom. -/
theorem env_atom (W : Word) (b c : ℕ) (buf o : Word) :
    WAt eWc [buf, ctxW W b c, o] W ∧ NAt eBc [buf, ctxW W b c, o] b ∧
      NAt eCc [buf, ctxW W b c, o] c := by
  refine ⟨fun ys => ?_, fun ys => ?_, fun ys => ?_⟩
  · rw [eWc, ev_app, WAt_var (by simp) ys]; simp [ctxW]
  · rw [nv, eBc, ev_app, WAt_var (by simp) ys]; simp [ctxW]
  · rw [nv, eCc, ev_app, WAt_var (by simp) ys]; simp [ctxW]

/-- The names of the variables of the kept tokens. -/
theorem env_vars (W : Word) (b c : ℕ) (buf o : Word) :
    NAt eI1 [buf, ctxW W b c, o]
        (if (varsOf (dec buf)).head? = some .y then c else b) ∧
      NAt eI2 [buf, ctxW W b c, o]
        (if (varsOf (dec buf)).tail.head? = some .y then c else b) := by
  obtain ⟨-, hb, hc⟩ := env_atom W b c buf o
  refine ⟨NAt_ite (fun ys => ?_) hc hb, NAt_ite (fun ys => ?_) hc hb⟩
  · rw [Tr, ev_app, WAt_var (by simp) ys]; simp [isY1W]
  · rw [Tr, ev_app, WAt_var (by simp) ys]; simp [isY2W]

/-- The variables of the kept tokens of an atom whose terms are variables. -/
theorem varsOf_tail_ord (n : ℕ) (v₁ v₂ : Var) :
    varsOf (numTokens n ++ (termTokens (.var v₁) ++ termTokens (.var v₂))) = [v₁, v₂] := by
  rw [varsOf_numTokens]
  cases v₁ <;> cases v₂ <;> rfl

/-- The variables of the kept tokens of a predicate whose terms are variables. -/
theorem varsOf_tail_rel (P : ℕ) (vs : List Var) :
    varsOf (atomTail (.rel P (vs.map Term.var))) = vs := by
  rw [atomTail, varsOf_numTokens]
  simp only [varsOf, List.filterMap_append] at *
  have := varsOf_vars vs
  simp only [varsOf] at this
  simp [this, tokVar]

/-- The name of a variable under the assignment. -/
theorem asg_y (b c : ℕ) (v : Var) : (if v = .y then c else b) = asg b c v := by
  cases v <;> rfl

/-- The orders and the successor of a structure at the names `b` and `c` are the bits. -/
def OrdAt (T : Procedure) (W : Word) (𝔄 : Struct ℕ ℕ ℕ) (b c : ℕ) : Prop :=
  ∀ x y, (x = b ∨ x = c) → (y = b ∨ y = c) →
    (𝔄.ord (.le 1) x y ↔ pb T W x y 0) ∧ (𝔄.ord (.le 2) x y ↔ pb T W x y 1) ∧
      (𝔄.ord (.succ 2) x y ↔ pb T W x y 2)

/-- The names of the assignment are `b` or `c`. -/
theorem asg_mem (b c : ℕ) (v : Var) : asg b c v = b ∨ asg b c v = c := by
  cases v
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The condition of an atom is its truth. -/
theorem cE_atom {T : Procedure} {W : Word} {b c : ℕ} (𝔄 : Struct ℕ ℕ ℕ) (α : Atom ℕ ℕ)
    (hv : ∀ t ∈ α.terms, ∃ v, t = Term.var v) (hO : ∀ o s t, α = .ord o s t → o ∈ O)
    (ho : OrdAt T W 𝔄 b c)
    (hrel : ∀ P (vs : List Var), α = .rel P (vs.map Term.var) →
      (RelCond T W b c P vs ↔ 𝔄.rel P (vs.map (asg b c))))
    (o : Word) :
    Tr (cE T (atomHead α)) (enc [(atomTail α).flatMap Token.bits, ctxW W b c, o]) ↔
      𝔄.HoldsAtom (asg b c) α := by
  set buf := (atomTail α).flatMap Token.bits with hbuf
  obtain ⟨hw, -, -⟩ := env_atom W b c buf o
  obtain ⟨h1, h2⟩ := env_vars W b c buf o
  have hvb : varsOf (dec buf) = varsOf (atomTail α) := by
    rw [hbuf, dec_bits]
  rw [hvb] at h1 h2
  have e0 : ∀ e : Ex, Tr e (enc [buf, ctxW W b c, o]) =
      Tr e (enc ([buf, ctxW W b c, o] ++ [])) := fun e => by rw [List.append_nil]
  rcases α with ⟨s, t⟩ | ⟨o', s, t⟩ | ⟨P, ts⟩
  · obtain ⟨v₁, rfl⟩ := hv s (by simp [Atom.terms])
    obtain ⟨v₂, rfl⟩ := hv t (by simp [Atom.terms])
    have hvs : varsOf (atomTail (.eq (.var v₁) (.var v₂))) = [v₁, v₂] := by
      cases v₁ <;> cases v₂ <;> rfl
    rw [hvs] at h1 h2
    simp only [atomHead, cE, e0, tr_beqn, h1 [], h2 [], Struct.HoldsAtom, Struct.val]
    simp only [List.head?_cons, List.tail_cons, Option.some.injEq]
    rw [asg_y, asg_y]
  · obtain ⟨v₁, rfl⟩ := hv s (by simp [Atom.terms])
    obtain ⟨v₂, rfl⟩ := hv t (by simp [Atom.terms])
    have hO' := hO o' _ _ rfl
    have hm₁ := asg_mem b c v₁
    have hm₂ := asg_mem b c v₂
    simp only [O, Set.mem_insert_iff, Set.mem_singleton_iff] at hO'
    rcases hO' with rfl | rfl | rfl
    · have hvs := varsOf_tail_ord 1 v₁ v₂
      have hd : digitsOf (atomTail (.ord (.le 1) (.var v₁) (.var v₂))) = [true] := by
        rw [atomTail, digitsOf_numTokens]; simp
      simp only [atomTail] at hd
      rw [atomTail, hvs] at h1 h2
      simp only [List.head?_cons, List.tail_cons, Option.some.injEq, asg_y] at h1 h2
      have hc : Tr (.app isOneW polyTime_isOneW (.var 0)) (enc [buf, ctxW W b c, o]) := by
        rw [Tr, ev_app, ev_var]
        simp only [List.getD_cons_zero, isOneW, hbuf, dec_bits, atomTail, hd]
        simp
      simp only [atomHead, cE, tr_ite, hc, true_and, not_true_eq_false, false_and, or_false,
        Struct.HoldsAtom, Struct.val]
      rw [e0, tr_ePb hw h1 h2 (NAt_num 0 _) []]
      exact ((ho _ _ hm₁ hm₂).1).symm
    · have hvs := varsOf_tail_ord 2 v₁ v₂
      have hd : digitsOf (atomTail (.ord (.le 2) (.var v₁) (.var v₂))) = [false, true] := by
        rw [atomTail, digitsOf_numTokens]; decide
      simp only [atomTail] at hd
      rw [atomTail, hvs] at h1 h2
      simp only [List.head?_cons, List.tail_cons, Option.some.injEq, asg_y] at h1 h2
      have hc : ¬ Tr (.app isOneW polyTime_isOneW (.var 0)) (enc [buf, ctxW W b c, o]) := by
        rw [Tr, ev_app, ev_var]
        simp only [List.getD_cons_zero, isOneW, hbuf, dec_bits, atomTail, hd]
        simp
      simp only [atomHead, cE, tr_ite, hc, false_and, not_false_eq_true, true_and, false_or,
        Struct.HoldsAtom, Struct.val]
      rw [e0, tr_ePb hw h1 h2 (NAt_num 1 _) []]
      exact ((ho _ _ hm₁ hm₂).2.1).symm
    · have hvs := varsOf_tail_ord 2 v₁ v₂
      rw [atomTail, hvs] at h1 h2
      simp only [List.head?_cons, List.tail_cons, Option.some.injEq, asg_y] at h1 h2
      simp only [atomHead, cE, Struct.HoldsAtom, Struct.val]
      rw [e0, tr_ePb hw h1 h2 (NAt_num 2 _) []]
      exact ((ho _ _ hm₁ hm₂).2.2).symm
  · obtain ⟨vs, rfl⟩ := terms_vars ts (fun t ht => hv t (by simpa [Atom.terms] using ht))
    rw [varsOf_tail_rel] at h1 h2
    have hK := NAt_eK0 (T := T) hw
    simp only [atomHead, cE]
    rw [tr_bany, ← List.append_nil [buf, ctxW W b c, o], hK [], List.append_nil]
    have hH : 𝔄.HoldsAtom (asg b c) (.rel P (vs.map Term.var)) ↔ 𝔄.rel P (vs.map (asg b c)) := by
      simp only [Struct.HoldsAtom, List.map_map]
      rfl
    rw [hH, ← hrel P vs rfl, RelCond]
    refine exists_congr fun k => and_congr_right fun _ => ?_
    have hw' := hw.ext [List.replicate k true]
    have hk : NAt (.var 3) ([buf, ctxW W b c, o] ++ [List.replicate k true]) k :=
      NAt_loop [buf, ctxW W b c, o] k
    have hf : Tr (eFst T eWc (.var 3) 4) (enc ([buf, ctxW W b c, o] ++ [List.replicate k true]))
        ↔ ∀ j' < k, keyAt T W j' ≠ keyAt T W k := tr_eFst hw' hk
    have hkey : ev (keyEW (eU T eWc)) (enc ([buf, ctxW W b c, o] ++ [List.replicate k true])) =
        kwM (uOf T W).length (P, vs.length) := by
      have := ev_keyEW (eU T eWc) P (vs.map Term.var) (by simp)
        [ctxW W b c, o, List.replicate k true]
      rw [hbuf]
      simp only [List.cons_append, List.nil_append]
      rw [this]
      have hu := WAt_eU (T := T) hw [List.replicate k true]
      simp only [List.cons_append, List.nil_append, hbuf] at hu
      rw [hu, List.length_map]
    rw [tr_band, tr_band, hf, tr_eqw, hkey, ← List.append_nil (_ ++ _),
      WAt_eKey hw' hk [], tr_eR hw' hk (h1.ext _) (h2.ext _) []]

/-- The truth of a core at a pair, for a structure whose orders, successor and predicates at
the pair are given by the bits. -/
theorem evalAt_iff {T : Procedure} {W : Word} {i b c : ℕ} {χ₀ : Formula ℕ ℕ}
    (hcore : dec (coreWd T W i) = tokens χ₀) (hqf : χ₀.QuantifierFree)
    (hv : VarTerms χ₀) (hO : χ₀.ordSyms ⊆ O) (𝔄 : Struct ℕ ℕ ℕ) (ho : OrdAt T W 𝔄 b c)
    (hrel : ∀ P (vs : List Var), Atom.rel P (vs.map Term.var) ∈ χ₀.atoms →
      (RelCond T W b c P vs ↔ 𝔄.rel P (vs.map (asg b c)))) :
    evalAt T W i b c ↔ 𝔄.Sat (asg b c) χ₀ := by
  rw [evalAt, runW_tokens _ _ _ χ₀ hcore (countingFree_of_qf hqf) hv,
    Gv_evG 𝔄 (asg b c) (cE T) _ χ₀ hqf (fun α hα o => cE_atom 𝔄 α (hv α hα)
      (fun o' s t he => hO ⟨s, t, he ▸ hα⟩) ho (fun P vs he => hrel P vs (he ▸ hα)) o)]
  simp

/-! ### The conditions on the header of a line word -/

/-- The number of first occurrences of predicates. -/
def nFirst (T : Procedure) (W : Word) : ℕ :=
  ((List.range (K0Of T W)).filter
    (fun j => decide (∀ j' < j, keyAt T W j' ≠ keyAt T W j))).length

/-- The conditions on the header of a line word `pair v c`: the memory is a tuple, `v` is
the code of an `FO²[O]`-sentence, the stored run is a run of `T` on `v`, its output is the
code of a sentence in Scott normal form, the number of `1`-types is `2^k` for the number `k`
of predicates, and the line has the right number of bits. -/
structure HdrP (T : Procedure) (W : Word) : Prop where
  /-- The memory is a tuple. -/
  shape : cOf W = pair (yOf W) (pair (AOf W) (pair (aOf W) (DOf W)))
  /-- The input is the code of an `FO²[O]`-sentence. -/
  v : codeTest ⟨false, true, true, true⟩ (false, false) (pairFst W) = true
  /-- The stored run is a run. -/
  run : (yOf W).length ≤ T.bound.eval (pairFst W).length
  /-- Its output is the code of a sentence without counting quantifiers and constants, with
  unary and binary predicates. -/
  u : codeTest ⟨false, false, false, true⟩ (false, false) (uOf T W) = true
  /-- Its output has the shape of a sentence in Scott normal form. -/
  sh : ShapeOK (dec (uOf T W))
  /-- The number of `1`-types. -/
  A : Nat.bits (AOf W).length = List.replicate (nFirst T W) false ++ [true]
  /-- The number of bits of the line. -/
  D : (DOf W).length = 5 * NOf T W + NOf T W * NOf T W * (4 + K0Of T W)

/-! ### Expressions of the parts of a view -/

/-- The distinguished element, in unary. -/
def eaU (w : Ex) : Ex := .app (fun x => x.map (fun _ => true)) (polyTime_map _) (ea w)
/-- The domain. -/
def eDm (w n : Ex) : Ex := eBit w (.mul (num 5) n)
/-- The sets `B^{δ,η}`. -/
def eBB (w : Ex) (δ : Side) (η : Extreme) (n : Ex) : Ex :=
  eBit w (add (.mul (num 5) n) (num (offB δ η)))
/-- The witnesses. -/
def eWs (T : Procedure) (w b c : Ex) : Ex := ePb T w b c (num 3)
/-- `⪯₁`. -/
def eO1 (T : Procedure) (w b c : Ex) : Ex := ePb T w b c (num 0)
/-- `⪯₂`. -/
def eO2 (T : Procedure) (w b c : Ex) : Ex := ePb T w b c (num 1)
/-- `S₂`. -/
def eS2 (T : Procedure) (w b c : Ex) : Ex := ePb T w b c (num 2)
/-- The truth of `χ`. -/
def eE0 (T : Procedure) (w b c : Ex) : Ex := eEv T w (.lit []) b c
/-- The truth of `χₜ`. -/
def eEs (T : Procedure) (w t b c : Ex) : Ex := eEv T w (.cat (num 1) t) b c

/-- The two sides, with the distinguished element of `w`. -/
def eSide (T : Procedure) (w : Ex) : Side → Ex → Ex
  | .below, x => band (eDm w x) (eO2 T w x (eaU w))
  | .above, x => band (eDm w x) (band (eO2 T w (eaU w) x) (bnot (eO2 T w x (eaU w))))

/-- `x` lies strictly on the side of `y` counted by `η` in `⪯₁` of `w`. -/
def eStv (T : Procedure) (w : Ex) : Extreme → Ex → Ex → Ex
  | .min, x, y => band (eO1 T w x y) (bnot (eO1 T w y x))
  | .max, x, y => band (eO1 T w y x) (bnot (eO1 T w x y))

/-- The `1`-type of `x` in `wx` is that of `y` in `wy`, with the occurrences of `w₀`; `d` is
the depth of the environment. -/
def eTpEq (T : Procedure) (w₀ wx x wy y : Ex) (d : ℕ) : Ex :=
  band (biff (eO1 T wx x x) (eO1 T wy y y)) (band (biff (eO2 T wx x x) (eO2 T wy y y))
    (band (biff (eS2 T wx x x) (eS2 T wy y y))
      (ball (eK0 T w₀) (bimp (eFst T w₀ (.var d) (d + 1))
        (biff (eR T wx (.var d) x x) (eR T wy (.var d) y y))))))

/-! ### Expressions of the conditions -/

/-- The header. -/
def eHdr (T : Procedure) (w : Ex) (d : ℕ) : Ex :=
  band (.eqw (eC w) (.pr (eY w) (.pr (eA w) (.pr (ea w) (eD w)))))
  (band (.app (fun x => [codeTest ⟨false, true, true, true⟩ (false, false) x])
      (polyTime_codeTest _ _) (.app pairFst polyTime_pairFst w))
  (band (.lenle (eY w) (.app (fun x => List.replicate (T.bound.eval x.length) true)
      (polyTime_replicate_eval _ _) (.app pairFst polyTime_pairFst w)))
  (band (.app (fun x => [codeTest ⟨false, false, false, true⟩ (false, false) x])
      (polyTime_codeTest _ _) (eU T w))
  (band (band (.app fpW polyTime_fpW (eU T w))
      (band (ball (eM T w) (.app midW polyTime_midW (.app sW polyTime_sW (.pr (.var d) (eU T w)))))
        (.app lastW polyTime_lastW (.app sW polyTime_sW (.pr (eM T w) (eU T w))))))
  (band (.eqw (.app (fun x => Nat.bits x.length) polyTime_bits_length (eA w))
      (.cat (.app (fun x => x.map (fun _ => false)) (polyTime_map _)
        (cnt (eK0 T w) (eFst T w (.var d) (d + 1)))) (.lit [true])))
    (beqn (eD w) (add (.mul (num 5) (eN T w))
      (.mul (.mul (eN T w) (eN T w)) (add (num 4) (eK0 T w))))))))))

/-- A linear order on the domain. -/
def eLin (T : Procedure) (w : Ex) (o : Ex → Ex → Ex) (d : ℕ) : Ex :=
  let N := eN T w
  let b := Ex.var d
  let c := Ex.var (d + 1)
  let e := Ex.var (d + 2)
  band (ball N (bimp (eDm w b) (o b b)))
  (band (ball N (ball N (bimp (eDm w b) (bimp (eDm w c) (bimp (o b c) (bimp (o c b)
      (beqn b c)))))))
  (band (ball N (ball N (ball N (bimp (eDm w b) (bimp (eDm w c) (bimp (eDm w e)
      (bimp (o b c) (bimp (o c e) (o b e)))))))))
    (ball N (ball N (bimp (eDm w b) (bimp (eDm w c) (bor (o b c) (o c b))))))))

/-- The four pairs of a side and an extreme. -/
def sides : List (Side × Extreme) :=
  [(.below, .min), (.below, .max), (.above, .min), (.above, .max)]

/-- The conjunction of a list of tests. -/
def bAll : List Ex → Ex
  | [] => tt
  | e :: es => band e (bAll es)

/-- (L2) for one side and extreme. -/
def eExt (T : Procedure) (w : Ex) (d : ℕ) (δ : Side) (η : Extreme) : Ex :=
  let b := Ex.var d
  let c := Ex.var (d + 1)
  ball (eN T w) (bimp (eDm w b) (biff (eBB w δ η b) (band (eSide T w δ b)
    (blt (cnt (eN T w) (band (band (eSide T w δ c) (eTpEq T w w c w b (d + 2)))
      (eStv T w η c b))) (add (eM T w) (num 1))))))

/-- The conditions on a single line. -/
def eValid (T : Procedure) (w : Ex) (d : ℕ) : Ex :=
  let N := eN T w
  let b := Ex.var d
  let c := Ex.var (d + 1)
  let e := Ex.var (d + 2)
  bAll [bnot (eDm w (num 0)),
    .lenle (cnt N (eDm w b)) (eL T w),
    blt (eaU w) N,
    eDm w (eaU w),
    bAll (sides.map fun p => ball N (bimp (eBB w p.1 p.2 b) (eDm w b))),
    ball N (bimp (eDm w b) (ball N (bimp (eWs T w b c) (band (eDm w c) (bnot (beqn c b)))))),
    ball N (bimp (eDm w b) (.lenle (cnt N (eWs T w b c)) (eM T w))),
    eLin T w (eO1 T w) d,
    eLin T w (eO2 T w) d,
    ball N (ball N (bimp (eDm w b) (bimp (eDm w c) (eE0 T w b c)))),
    ball N (ball N (bimp (eDm w b) (bimp (eDm w c) (bimp (eS2 T w b c)
      (band (band (eO2 T w b c) (bnot (eO2 T w c b)))
        (bnot (bany N (band (eDm w e) (band (band (eO2 T w b e) (bnot (eO2 T w e b)))
          (band (eO2 T w e c) (bnot (eO2 T w c e)))))))))))),
    bAll (sides.map fun p => eExt T w d p.1 p.2),
    ball (eM T w) (bany N (band (eWs T w (eaU w) c) (eEs T w b (eaU w) c)))]

/-- The initial condition. -/
def eInit (T : Procedure) (w : Ex) (d : ℕ) : Ex :=
  ball (eN T w) (biff (band (eDm w (.var d)) (eO2 T w (.var d) (eaU w))) (beqn (.var d) (eaU w)))

/-- The final condition. -/
def eFinal (T : Procedure) (w : Ex) (d : ℕ) : Ex :=
  ball (eN T w) (bnot (band (eDm w (.var d))
    (band (eO2 T w (eaU w) (.var d)) (bnot (eO2 T w (.var d) (eaU w))))))

/-- (G4) below, for one extreme. -/
def eG4b (T : Procedure) (w w' : Ex) (d : ℕ) (η : Extreme) : Ex :=
  let b := Ex.var d
  let c := Ex.var (d + 1)
  ball (eN T w) (bimp (bor (eDm w b) (eDm w' b))
    (band (biff (eBB w' .below η b) (band (bor (eBB w .below η b) (beqn b (eaU w')))
      (blt (cnt (eN T w) (band (band (bor (eBB w .below η c) (beqn c (eaU w')))
          (eTpEq T w w c w b (d + 2))) (eStv T w η c b))) (add (eM T w) (num 1)))))
      (bimp (eBB w' .below η b) (eTpEq T w w' b w b (d + 1)))))

/-- (G4) above, for one extreme. -/
def eG4a (T : Procedure) (w w' : Ex) (d : ℕ) (η : Extreme) : Ex :=
  let b := Ex.var d
  let c := Ex.var (d + 1)
  ball (eN T w) (bimp (bor (eDm w b) (eDm w' b))
    (band (biff (eBB w .above η b) (band (bor (eBB w' .above η b) (beqn b (eaU w')))
      (blt (cnt (eN T w) (band (band (bor (eBB w' .above η c) (beqn c (eaU w')))
          (eTpEq T w w' c w' b (d + 2))) (eStv T w' η c b))) (add (eM T w) (num 1)))))
      (bimp (eBB w .above η b) (eTpEq T w w b w' b (d + 1)))))

/-- The gluing rules. -/
def eGlue (T : Procedure) (w w' : Ex) (d : ℕ) : Ex :=
  let N := eN T w
  let b := Ex.var d
  let c := Ex.var (d + 1)
  let a := eaU w
  let a' := eaU w'
  bAll [band (eDm w a') (eDm w' a),
    band (eS2 T w a a') (eS2 T w' a a'),
    ball N (ball N (bimp (band (eDm w b) (eDm w' b)) (bimp (band (eDm w c) (eDm w' c))
      (band (band (biff (eO1 T w b c) (eO1 T w' b c)) (band (biff (eO2 T w b c) (eO2 T w' b c))
        (biff (eS2 T w b c) (eS2 T w' b c))))
        (ball (eK0 T w) (bimp (eFst T w (.var (d + 2)) (d + 3))
          (biff (eR T w (.var (d + 2)) b c) (eR T w' (.var (d + 2)) b c)))))))),
    ball N (bimp (band (eDm w b) (eDm w' b)) (ball N
      (biff (band (eWs T w b c) (eDm w' c)) (band (eWs T w' b c) (eDm w c))))),
    ball N (bimp (band (band (eDm w b) (band (eO2 T w a b) (bnot (eO2 T w b a))))
      (bnot (beqn b a'))) (band (eDm w' b) (band (eO2 T w' a' b) (bnot (eO2 T w' b a'))))),
    ball N (bimp (band (band (eDm w' b) (eO2 T w' b a')) (bnot (beqn b a')))
      (band (eDm w b) (eO2 T w b a))),
    band (eG4b T w w' d .min) (eG4b T w w' d .max),
    band (eG4a T w w' d .min) (eG4a T w w' d .max)]

/-! ### Helpers: values in environments -/

section
variable {T : Procedure} {w : Ex} {xs : List Word} {W : Word}

/-- A value in the environment itself. -/
theorem WAt.at0 {e : Ex} {xs : List Word} {W : Word} (h : WAt e xs W) : ev e (enc xs) = W := by
  simpa using h []

/-- A number in the environment itself. -/
theorem NAt.at0 {e : Ex} {xs : List Word} {n : ℕ} (h : NAt e xs n) : nv e (enc xs) = n := by
  simpa using h []

/-- The length of an environment with one more entry. -/
theorem len_snoc {xs : List Word} {d d' : ℕ} (hd : xs.length = d) (a : Word) (h : d + 1 = d') :
    (xs ++ [a]).length = d' := by simp [hd, h]

/-- The loop variable at a given depth. -/
theorem NAt_loopD {xs : List Word} {d : ℕ} (hd : xs.length = d) (k : ℕ) :
    NAt (.var d) (xs ++ [List.replicate k true]) k := hd ▸ NAt_loop xs k

/-- The loop variable at a given depth, as a value. -/
theorem WAt_loopD {xs : List Word} {d : ℕ} (hd : xs.length = d) (k : ℕ) :
    WAt (.var d) (xs ++ [List.replicate k true]) (List.replicate k true) := by
  subst hd
  have := WAt_var (xs := xs ++ [List.replicate k true]) (i := xs.length) (by simp)
  simpa using this

/-- A number from a value in unary. -/
theorem NAt_rep {e : Ex} {xs : List Word} {n : ℕ} (h : WAt e xs (List.replicate n true)) :
    NAt e xs n := fun ys => by rw [nv, h ys, List.length_replicate]

/-- A bounded universal test with a known bound. -/
theorem tr_ballN {n b : Ex} {xs : List Word} {N : ℕ} (hn : NAt n xs N) :
    Tr (ball n b) (enc xs) ↔ ∀ k < N, Tr b (enc (xs ++ [List.replicate k true])) := by
  rw [tr_ball, hn.at0]

/-- A bounded existential test with a known bound. -/
theorem tr_banyN {n b : Ex} {xs : List Word} {N : ℕ} (hn : NAt n xs N) :
    Tr (bany n b) (enc xs) ↔ ∃ k < N, Tr b (enc (xs ++ [List.replicate k true])) := by
  rw [tr_bany, hn.at0]

/-- A count with a known bound, as the length of a filter. -/
theorem nv_cntL {n b : Ex} {xs : List Word} {N : ℕ} (hn : NAt n xs N) (p : ℕ → Prop)
    [DecidablePred p] (hb : ∀ k < N, Tr b (enc (xs ++ [List.replicate k true])) ↔ p k) :
    nv (cnt n b) (enc xs) = ((List.range N).filter (fun k => decide (p k))).length := by
  rw [nv_cnt, hn.at0]
  congr 1
  apply List.filter_congr
  intro k hk
  rw [decide_eq_decide]
  exact hb k (List.mem_range.1 hk)

/-- A count with a known bound, as a cardinality. -/
theorem nv_cntS {n b : Ex} {xs : List Word} {N : ℕ} (hn : NAt n xs N) (p : ℕ → Prop)
    (hb : ∀ k < N, Tr b (enc (xs ++ [List.replicate k true])) ↔ p k) :
    nv (cnt n b) (enc xs) = {k | k < N ∧ p k}.ncard := by
  classical
  rw [nv_cntL hn p hb, ncard_lt_eq]

/-- The number of names, as in the header. -/
theorem NAt_eNH (hw : WAt w xs W) : NAt (eN T w) xs (bitsHd T W).N := NAt_eN hw

/-- The number `m`, as in the header. -/
theorem NAt_eMH (hw : WAt w xs W) : NAt (eM T w) xs (bitsHd T W).m := NAt_eM hw

/-- The bound `L`, as in the header. -/
theorem NAt_eLH (hw : WAt w xs W) : NAt (eL T w) xs (bitsHd T W).L := NAt_eL hw

/-- The number of occurrences, as in the header. -/
theorem NAt_eK0H (hw : WAt w xs W) : NAt (eK0 T w) xs (bitsHd T W).K0 := NAt_eK0 hw

/-- The distinguished element in unary. -/
theorem WAt_eaU (hw : WAt w xs W) :
    WAt (eaU w) xs (List.replicate (bitsView T W).a true) :=
  fun ys => by rw [eaU, ev_app, WAt_ea hw ys, List.map_const']; rfl

/-- The number of the distinguished element. -/
theorem NAt_eaU (hw : WAt w xs W) : NAt (eaU w) xs (bitsView T W).a :=
  NAt_rep (WAt_eaU hw)

/-- The expression of the domain holds at a name exactly if the name is in the domain of the
view. -/
theorem tr_eDm (hw : WAt w xs W) {n : Ex} {k : ℕ} (hn : NAt n xs k) :
    Tr (eDm w n) (enc xs) ↔ (bitsView T W).dm k := by
  have := tr_eBit hw (NAt_mul (NAt_num 5 xs) hn) []
  rwa [List.append_nil] at this

/-- The expression of a set `B^{δ,η}` holds at a name exactly if the name is in that set of
the view. -/
theorem tr_eBB (hw : WAt w xs W) {δ : Side} {η : Extreme} {n : Ex} {k : ℕ} (hn : NAt n xs k) :
    Tr (eBB w δ η n) (enc xs) ↔ (bitsView T W).B δ η k := by
  have := tr_eBit hw (NAt_add (NAt_mul (NAt_num 5 xs) hn) (NAt_num (offB δ η) xs)) []
  rwa [List.append_nil] at this

/-- The expression of the witnesses holds at a pair exactly if the view records the second
name as a witness of the first. -/
theorem tr_eWs (hw : WAt w xs W) {b c : Ex} {nb nc : ℕ} (hb : NAt b xs nb) (hc : NAt c xs nc) :
    Tr (eWs T w b c) (enc xs) ↔ (bitsView T W).ws nb nc := by
  have := tr_ePb (T := T) hw hb hc (NAt_num 3 xs) []
  rwa [List.append_nil] at this

/-- The expression of `⪯₁` holds at a pair exactly if `⪯₁` of the view holds there. -/
theorem tr_eO1 (hw : WAt w xs W) {b c : Ex} {nb nc : ℕ} (hb : NAt b xs nb) (hc : NAt c xs nc) :
    Tr (eO1 T w b c) (enc xs) ↔ (bitsView T W).o1 nb nc := by
  have := tr_ePb (T := T) hw hb hc (NAt_num 0 xs) []
  rwa [List.append_nil] at this

/-- The expression of `⪯₂` holds at a pair exactly if `⪯₂` of the view holds there. -/
theorem tr_eO2 (hw : WAt w xs W) {b c : Ex} {nb nc : ℕ} (hb : NAt b xs nb) (hc : NAt c xs nc) :
    Tr (eO2 T w b c) (enc xs) ↔ (bitsView T W).o2 nb nc := by
  have := tr_ePb (T := T) hw hb hc (NAt_num 1 xs) []
  rwa [List.append_nil] at this

/-- The expression of `S₂` holds at a pair exactly if `S₂` of the view holds there. -/
theorem tr_eS2 (hw : WAt w xs W) {b c : Ex} {nb nc : ℕ} (hb : NAt b xs nb) (hc : NAt c xs nc) :
    Tr (eS2 T w b c) (enc xs) ↔ (bitsView T W).s2 nb nc := by
  have := tr_ePb (T := T) hw hb hc (NAt_num 2 xs) []
  rwa [List.append_nil] at this

/-- The expression of an occurrence of a predicate holds at a pair exactly if the relation of
this occurrence in the view holds there. -/
theorem tr_eRV (hw : WAt w xs W) {j b c : Ex} {nj nb nc : ℕ} (hj : NAt j xs nj)
    (hb : NAt b xs nb) (hc : NAt c xs nc) :
    Tr (eR T w j b c) (enc xs) ↔ (bitsView T W).r nj nb nc := by
  have := tr_eR (T := T) hw hj hb hc []
  rwa [List.append_nil] at this

/-- The expression of the truth of `χ` holds at a pair exactly if `χ` holds there in the
view. -/
theorem tr_eE0 (hw : WAt w xs W) {b c : Ex} {nb nc : ℕ} (hb : WAt b xs (List.replicate nb true))
    (hc : WAt c xs (List.replicate nc true)) :
    Tr (eE0 T w b c) (enc xs) ↔ (bitsView T W).e0 nb nc := by
  have := tr_eEv (T := T) (ni := 0) hw (WAt_lit [] xs) hb hc []
  rwa [List.append_nil] at this

/-- The expression of the truth of `χₜ` holds at a pair exactly if `χₜ` holds there in the
view. -/
theorem tr_eEs (hw : WAt w xs W) {t b c : Ex} {nt nb nc : ℕ}
    (ht : WAt t xs (List.replicate nt true)) (hb : WAt b xs (List.replicate nb true))
    (hc : WAt c xs (List.replicate nc true)) :
    Tr (eEs T w t b c) (enc xs) ↔ (bitsView T W).es nt nb nc := by
  have hi : WAt (.cat (num 1) t) xs (List.replicate (nt + 1) true) := fun ys => by
    rw [ev_cat, ht ys]
    simp [num, List.replicate_succ]
  have := tr_eEv (T := T) hw hi hb hc []
  rwa [List.append_nil] at this

/-- The expression of a side holds at a name exactly if the name is on that side of the
view. -/
theorem tr_eSide (hw : WAt w xs W) {δ : Side} {x : Ex} {k : ℕ} (hx : NAt x xs k) :
    Tr (eSide T w δ x) (enc xs) ↔ inSide (bitsView T W) δ k := by
  cases δ <;> simp only [eSide, inSide, tr_band, tr_bnot, tr_eDm (T := T) hw hx,
    tr_eO2 hw hx (NAt_eaU (T := T) hw), tr_eO2 hw (NAt_eaU (T := T) hw) hx]

/-- The expression of lying strictly on a side in `⪯₁` holds exactly if `stv` holds for `⪯₁`
of the view. -/
theorem tr_eStv (hw : WAt w xs W) {η : Extreme} {x y : Ex} {kx ky : ℕ} (hx : NAt x xs kx)
    (hy : NAt y xs ky) : Tr (eStv T w η x y) (enc xs) ↔ stv (bitsView T W).o1 η kx ky := by
  cases η <;> simp only [eStv, stv, tr_band, tr_bnot, tr_eO1 hw hx hy, tr_eO1 hw hy hx]

/-- The expression of the first occurrences, at a given depth, holds at a place exactly if
the header marks it as a first occurrence. -/
theorem tr_eFstD {d : ℕ} (hd : xs.length = d) (hw : WAt w xs W) {j : Ex} {n : ℕ}
    (hj : NAt j xs n) : Tr (eFst T w j d) (enc xs) ↔ (bitsHd T W).fst n := by
  subst hd
  exact tr_eFst hw hj

/-- The expression of the equality of `1`-types, at a given depth, holds exactly if `tpEq`
holds for the two views and names. -/
theorem tr_eTpEq {d : ℕ} (hd : xs.length = d) {w₀ wx wy x y : Ex} {W₀ Wx Wy : Word}
    {kx ky : ℕ} (h0 : WAt w₀ xs W₀) (hwx : WAt wx xs Wx) (hx : NAt x xs kx)
    (hwy : WAt wy xs Wy) (hy : NAt y xs ky) :
    Tr (eTpEq T w₀ wx x wy y d) (enc xs) ↔
      tpEq (bitsHd T W₀) (bitsView T Wx) kx (bitsView T Wy) ky := by
  simp only [eTpEq, tpEq, tr_band, tr_biff, tr_eO1 hwx hx hx, tr_eO1 hwy hy hy,
    tr_eO2 hwx hx hx, tr_eO2 hwy hy hy, tr_eS2 hwx hx hx, tr_eS2 hwy hy hy,
    tr_ballN (NAt_eK0H h0)]
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (forall₂_congr fun k _ => ?_)))
  rw [tr_bimp, tr_eFstD (len_snoc hd _ rfl) (h0.ext _) (NAt_loopD hd k), tr_biff,
    tr_eRV (hwx.ext _) (NAt_loopD hd k) (hx.ext _) (hx.ext _),
    tr_eRV (hwy.ext _) (NAt_loopD hd k) (hy.ext _) (hy.ext _)]

/-- A conjunction over the four sides and extremes. -/
theorem tr_bAll_sides (f : Side × Extreme → Ex) (u : List Lt) :
    Tr (bAll (sides.map f)) u ↔ ∀ δ η, Tr (f (δ, η)) u := by
  simp only [sides, List.map_cons, List.map_nil, bAll, tr_band, tr_tt, and_true]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩ δ η
    cases δ <;> cases η <;> assumption
  · intro h
    exact ⟨h _ _, h _ _, h _ _, h _ _⟩

/-- A statement for both extremes. -/
theorem forall_extreme {P : Extreme → Prop} : (∀ η, P η) ↔ P .min ∧ P .max :=
  ⟨fun h => ⟨h _, h _⟩, fun h η => by cases η; exacts [h.1, h.2]⟩

/-- The expression of a linear order on the domain holds exactly if the relation decided by
its argument is a linear order on the domain of the view (`LinV`). -/
theorem tr_eLin (hw : WAt w xs W) {o : Ex → Ex → Ex} {P : ℕ → ℕ → Prop}
    (ho : ∀ (xs' : List Word) (b c : Ex) (nb nc : ℕ), WAt w xs' W → NAt b xs' nb →
      NAt c xs' nc → (Tr (o b c) (enc xs') ↔ P nb nc)) :
    Tr (eLin T w o xs.length) (enc xs) ↔ LinV (bitsHd T W).N (bitsView T W).dm P := by
  have hd : xs.length = xs.length := rfl
  have hN := NAt_eNH (T := T) hw
  simp only [eLin, LinV, tr_band]
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ ?_))
  · rw [tr_ballN hN]
    refine forall₂_congr fun b _ => ?_
    have hb := NAt_loopD hd b
    have hw1 := hw.ext [List.replicate b true]
    rw [tr_bimp, tr_eDm (T := T) hw1 hb, ho _ _ _ _ _ hw1 hb hb]
  · rw [tr_ballN hN]
    refine forall₂_congr fun b _ => ?_
    have hb := NAt_loopD hd b
    have hw1 := hw.ext [List.replicate b true]
    have hd1 := len_snoc hd (List.replicate b true) rfl
    rw [tr_ballN (NAt_eNH (T := T) hw1)]
    refine forall₂_congr fun c _ => ?_
    have hc := NAt_loopD hd1 c
    have hb2 := hb.ext [List.replicate c true]
    have hw2 := hw1.ext [List.replicate c true]
    simp only [tr_bimp, tr_eDm (T := T) hw2 hb2, tr_eDm (T := T) hw2 hc,
      ho _ _ _ _ _ hw2 hb2 hc, ho _ _ _ _ _ hw2 hc hb2, tr_beqn, hb2.at0, hc.at0]
  · rw [tr_ballN hN]
    refine forall₂_congr fun b _ => ?_
    have hb := NAt_loopD hd b
    have hw1 := hw.ext [List.replicate b true]
    have hd1 := len_snoc hd (List.replicate b true) rfl
    rw [tr_ballN (NAt_eNH (T := T) hw1)]
    refine forall₂_congr fun c _ => ?_
    have hc := NAt_loopD hd1 c
    have hb2 := hb.ext [List.replicate c true]
    have hw2 := hw1.ext [List.replicate c true]
    have hd2 := len_snoc (d' := xs.length + 2) hd1 (List.replicate c true) rfl
    rw [tr_ballN (NAt_eNH (T := T) hw2)]
    refine forall₂_congr fun e _ => ?_
    have he := NAt_loopD hd2 e
    have hb3 := hb2.ext [List.replicate e true]
    have hc3 := hc.ext [List.replicate e true]
    have hw3 := hw2.ext [List.replicate e true]
    simp only [tr_bimp, tr_eDm (T := T) hw3 hb3, tr_eDm (T := T) hw3 hc3,
      tr_eDm (T := T) hw3 he, ho _ _ _ _ _ hw3 hb3 hc3, ho _ _ _ _ _ hw3 hc3 he,
      ho _ _ _ _ _ hw3 hb3 he]
  · rw [tr_ballN hN]
    refine forall₂_congr fun b _ => ?_
    have hb := NAt_loopD hd b
    have hw1 := hw.ext [List.replicate b true]
    have hd1 := len_snoc hd (List.replicate b true) rfl
    rw [tr_ballN (NAt_eNH (T := T) hw1)]
    refine forall₂_congr fun c _ => ?_
    have hc := NAt_loopD hd1 c
    have hb2 := hb.ext [List.replicate c true]
    have hw2 := hw1.ext [List.replicate c true]
    simp only [tr_bimp, tr_bor, tr_eDm (T := T) hw2 hb2, tr_eDm (T := T) hw2 hc,
      ho _ _ _ _ _ hw2 hb2 hc, ho _ _ _ _ _ hw2 hc hb2]

/-- Equality of numbers with known values. -/
theorem tr_beqnN {a b : Ex} {xs : List Word} {m n : ℕ} (ha : NAt a xs m) (hb : NAt b xs n) :
    Tr (beqn a b) (enc xs) ↔ m = n := by
  rw [tr_beqn, ha.at0, hb.at0]

end

/-! ### The expressions decide the conditions -/

section
variable {T : Procedure} {w w' : Ex} {xs : List Word} {W W' : Word}

/-- The expression of the header holds exactly if the line word meets the conditions `HdrP`
on its header. -/
theorem tr_eHdr (hw : WAt w xs W) : Tr (eHdr T w xs.length) (enc xs) ↔ HdrP T W := by
  have hd : xs.length = xs.length := rfl
  simp only [eHdr, tr_band]
  refine Iff.trans (and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_
    (and_congr ?_ ?_)))))) ⟨fun ⟨a1, a2, a3, a4, a5, a6, a7⟩ => ⟨a1, a2, a3, a4, a5, a6, a7⟩,
      fun ⟨a1, a2, a3, a4, a5, a6, a7⟩ => ⟨a1, a2, a3, a4, a5, a6, a7⟩⟩
  · rw [tr_eqw, (WAt_eC hw).at0,
      (WAt_pr (WAt_eY hw) (WAt_pr (WAt_eA hw) (WAt_pr (WAt_ea hw) (WAt_eD hw)))).at0]
  · simp only [Tr, ev_app, hw.at0, List.cons.injEq, and_true]
  · simp only [tr_lenle, nv, eY, ev_app, hw.at0, List.length_replicate]
  · simp only [Tr, eU, ev_app, hw.at0, List.cons.injEq, and_true]
  · unfold ShapeOK
    refine and_congr ?_ (and_congr ?_ ?_)
    · simp only [Tr, eU, ev_app, hw.at0, fpW, List.cons.injEq, and_true, decide_eq_true_eq]
    · rw [tr_ballN (NAt_eM (T := T) hw)]
      refine forall₂_congr fun k _ => ?_
      simp only [Tr, eU, ev_app, ev_pr, (hw.ext [List.replicate k true]).at0,
        (WAt_loopD hd k).at0, midW, sW, pairFst_pair, pairSnd_pair, dec_bits,
        List.length_replicate, List.cons.injEq, and_true]
    · simp only [Tr, eU, eM, ev_app, ev_pr, hw.at0, lastW, sW, pairFst_pair, pairSnd_pair,
        dec_bits, numExW, numEx, List.length_map, List.cons.injEq, and_true]
  · have hc : (ev (cnt (eK0 T w) (eFst T w (.var xs.length) (xs.length + 1))) (enc xs)).length =
        nFirst T W :=
      nv_cntL (NAt_eK0 (T := T) hw) (fun j => ∀ j' < j, keyAt T W j' ≠ keyAt T W j)
        (fun k _ => tr_eFstD (len_snoc hd _ rfl) (hw.ext _) (NAt_loopD hd k))
    rw [tr_eqw]
    simp only [eA, ev_app, ev_cat, ev_lit, hw.at0, List.map_const', hc]
  · simp only [tr_beqn, nv_add, nv_mul, nv_num, (NAt_eN (T := T) hw).at0,
      (NAt_eK0 (T := T) hw).at0, (NAt_of_WAt (WAt_eD hw)).at0]

/-- The expression of the conditions on a single line holds exactly if the view of the line
word meets them (`ValidV`). -/
theorem tr_eValid (hw : WAt w xs W) :
    Tr (eValid T w xs.length) (enc xs) ↔ ValidV (bitsHd T W) (bitsView T W) := by
  have hd : xs.length = xs.length := rfl
  have hN := NAt_eNH (T := T) hw
  have ha := NAt_eaU (T := T) hw
  have hlin : ∀ (o : Ex → Ex → Ex) (P : ℕ → ℕ → Prop), (∀ (xs' : List Word) (b c : Ex)
      (nb nc : ℕ), WAt w xs' W → NAt b xs' nb → NAt c xs' nc →
        (Tr (o b c) (enc xs') ↔ P nb nc)) →
      (Tr (eLin T w o xs.length) (enc xs) ↔ LinV (bitsHd T W).N (bitsView T W).dm P) :=
    fun o P ho => tr_eLin hw ho
  simp only [eValid, bAll, tr_band, tr_tt, and_true]
  refine Iff.trans (and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_
    (and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_
    (and_congr ?_ ?_)))))))))))) ⟨fun ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13⟩ =>
      ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13⟩,
      fun ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13⟩ =>
      ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13⟩⟩
  · rw [tr_bnot, tr_eDm (T := T) hw (NAt_num 0 xs)]
  · rw [tr_lenle, nv_cntS hN _ (fun k _ => tr_eDm (T := T) (hw.ext _) (NAt_loopD hd k)),
      (NAt_eLH (T := T) hw).at0]
  · rw [tr_blt, ha.at0, hN.at0]
  · exact tr_eDm hw ha
  · rw [tr_bAll_sides]
    refine forall_congr' fun δ => forall_congr' fun η => ?_
    rw [tr_ballN hN]
    refine forall₂_congr fun b _ => ?_
    rw [tr_bimp, tr_eBB (T := T) (hw.ext _) (NAt_loopD hd b),
      tr_eDm (T := T) (hw.ext _) (NAt_loopD hd b)]
  · rw [tr_ballN hN]
    refine forall₂_congr fun b _ => ?_
    have hb := NAt_loopD hd b
    have hw1 := hw.ext [List.replicate b true]
    have hd1 := len_snoc hd (List.replicate b true) rfl
    rw [tr_bimp, tr_eDm (T := T) hw1 hb, tr_ballN (NAt_eNH (T := T) hw1)]
    refine imp_congr_right fun _ => forall₂_congr fun c _ => ?_
    have hc := NAt_loopD hd1 c
    have hb2 := hb.ext [List.replicate c true]
    have hw2 := hw1.ext [List.replicate c true]
    rw [tr_bimp, tr_eWs hw2 hb2 hc, tr_band, tr_eDm (T := T) hw2 hc, tr_bnot, tr_beqn, hc.at0,
      hb2.at0]
  · rw [tr_ballN hN]
    refine forall₂_congr fun b _ => ?_
    have hb := NAt_loopD hd b
    have hw1 := hw.ext [List.replicate b true]
    have hd1 := len_snoc hd (List.replicate b true) rfl
    rw [tr_bimp, tr_eDm (T := T) hw1 hb, tr_lenle,
      nv_cntS (NAt_eNH (T := T) hw1) _ (fun c _ => tr_eWs (hw1.ext _) (hb.ext _)
        (NAt_loopD hd1 c)), (NAt_eMH (T := T) hw1).at0]
  · exact hlin _ _ fun _ _ _ _ _ h hb hc => tr_eO1 h hb hc
  · exact hlin _ _ fun _ _ _ _ _ h hb hc => tr_eO2 h hb hc
  · rw [tr_ballN hN]
    refine forall₂_congr fun b _ => ?_
    have hb := WAt_loopD hd b
    have hw1 := hw.ext [List.replicate b true]
    have hd1 := len_snoc hd (List.replicate b true) rfl
    rw [tr_ballN (NAt_eNH (T := T) hw1)]
    refine forall₂_congr fun c _ => ?_
    have hc := WAt_loopD hd1 c
    have hb2 := hb.ext [List.replicate c true]
    have hw2 := hw1.ext [List.replicate c true]
    rw [tr_bimp, tr_bimp, tr_eDm (T := T) hw2 (NAt_rep hb2), tr_eDm (T := T) hw2 (NAt_rep hc),
      tr_eE0 hw2 hb2 hc]
  · rw [tr_ballN hN]
    refine forall₂_congr fun b _ => ?_
    have hb := NAt_loopD hd b
    have hw1 := hw.ext [List.replicate b true]
    have hd1 := len_snoc hd (List.replicate b true) rfl
    rw [tr_ballN (NAt_eNH (T := T) hw1)]
    refine forall₂_congr fun c _ => ?_
    have hc := NAt_loopD hd1 c
    have hb2 := hb.ext [List.replicate c true]
    have hw2 := hw1.ext [List.replicate c true]
    have hd2 := len_snoc (d' := xs.length + 2) hd1 (List.replicate c true) rfl
    simp only [tr_bimp, tr_band, tr_bnot, tr_eDm (T := T) hw2 hb2, tr_eDm (T := T) hw2 hc,
      tr_eS2 hw2 hb2 hc, tr_eO2 hw2 hb2 hc, tr_eO2 hw2 hc hb2, tr_banyN (NAt_eNH (T := T) hw2),
      tr_eDm (T := T) (hw2.ext [List.replicate _ true]) (NAt_loopD hd2 _),
      tr_eO2 (hw2.ext [List.replicate _ true]) (hb2.ext [List.replicate _ true])
        (NAt_loopD hd2 _),
      tr_eO2 (hw2.ext [List.replicate _ true]) (NAt_loopD hd2 _)
        (hb2.ext [List.replicate _ true]),
      tr_eO2 (hw2.ext [List.replicate _ true]) (hc.ext [List.replicate _ true])
        (NAt_loopD hd2 _),
      tr_eO2 (hw2.ext [List.replicate _ true]) (NAt_loopD hd2 _)
        (hc.ext [List.replicate _ true])]
  · rw [tr_bAll_sides]
    refine forall_congr' fun δ => forall_congr' fun η => ?_
    simp only [eExt]
    rw [tr_ballN hN]
    refine forall₂_congr fun b _ => ?_
    have hb := NAt_loopD hd b
    have hw1 := hw.ext [List.replicate b true]
    have hd1 := len_snoc hd (List.replicate b true) rfl
    rw [tr_bimp, tr_eDm (T := T) hw1 hb, tr_biff, tr_eBB (T := T) hw1 hb, tr_band,
      tr_eSide hw1 hb, tr_blt,
      nv_cntS (NAt_eNH (T := T) hw1) _ (fun c _ => tr_band.trans (and_congr
        (tr_band.trans (and_congr (tr_eSide (hw1.ext _) (NAt_loopD hd1 c))
          (tr_eTpEq (len_snoc (d' := xs.length + 2) hd1 (List.replicate c true) rfl)
            (hw1.ext _) (hw1.ext _) (NAt_loopD hd1 c) (hw1.ext _) (hb.ext _))))
        (tr_eStv (hw1.ext _) (NAt_loopD hd1 c) (hb.ext _)))),
      nv_add, (NAt_eMH (T := T) hw1).at0, nv_num]
  · rw [tr_ballN (NAt_eMH (T := T) hw)]
    refine forall₂_congr fun t _ => ?_
    have hw1 := hw.ext [List.replicate t true]
    have hd1 := len_snoc hd (List.replicate t true) rfl
    rw [tr_banyN (NAt_eNH (T := T) hw1)]
    refine exists_congr fun c => and_congr_right fun _ => ?_
    have hw2 := hw1.ext [List.replicate c true]
    rw [tr_band, tr_eWs hw2 (NAt_eaU (T := T) hw2) (NAt_loopD hd1 c),
      tr_eEs hw2 ((WAt_loopD hd t).ext _) (WAt_eaU (T := T) hw2) (WAt_loopD hd1 c)]

/-- The expression of the initial condition holds exactly if the view of the line word is
initial (`InitV`). -/
theorem tr_eInit (hw : WAt w xs W) :
    Tr (eInit T w xs.length) (enc xs) ↔ InitV (bitsHd T W) (bitsView T W) := by
  unfold eInit InitV
  rw [tr_ballN (NAt_eNH (T := T) hw)]
  refine forall₂_congr fun b _ => ?_
  have hb := NAt_loopD (rfl : xs.length = xs.length) b
  have hw1 := hw.ext [List.replicate b true]
  rw [tr_biff, tr_band, tr_eDm (T := T) hw1 hb, tr_eO2 hw1 hb (NAt_eaU (T := T) hw1), tr_beqn,
    hb.at0, (NAt_eaU (T := T) hw1).at0]

/-- The expression of the final condition holds exactly if the view of the line word is final
(`FinalV`). -/
theorem tr_eFinal (hw : WAt w xs W) :
    Tr (eFinal T w xs.length) (enc xs) ↔ FinalV (bitsHd T W) (bitsView T W) := by
  unfold eFinal FinalV
  rw [tr_ballN (NAt_eNH (T := T) hw)]
  refine forall₂_congr fun b _ => ?_
  have hb := NAt_loopD (rfl : xs.length = xs.length) b
  have hw1 := hw.ext [List.replicate b true]
  simp only [tr_bnot, tr_band, tr_eDm (T := T) hw1 hb, tr_eO2 hw1 hb (NAt_eaU (T := T) hw1),
    tr_eO2 hw1 (NAt_eaU (T := T) hw1) hb]

/-- The expression of the gluing rules holds exactly if the views of the two line words
satisfy them (`GlueV`). -/
theorem tr_eGlue (hw : WAt w xs W) (hw' : WAt w' xs W') :
    Tr (eGlue T w w' xs.length) (enc xs) ↔
      GlueV (bitsHd T W) (bitsView T W) (bitsView T W') := by
  have hd : xs.length = xs.length := rfl
  have hN := NAt_eNH (T := T) hw
  have ha := NAt_eaU (T := T) hw
  have ha' := NAt_eaU (T := T) hw'
  simp only [eGlue, bAll, tr_band, tr_tt, and_true]
  refine Iff.trans (and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_
    (and_congr ?_ (and_congr ?_ ?_))))))) ⟨fun ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ =>
      ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩,
      fun ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ => ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩⟩
  · rw [tr_eDm (T := T) hw ha', tr_eDm (T := T) hw' ha]
  · rw [tr_eS2 hw ha ha', tr_eS2 hw' ha ha']
  · rw [tr_ballN hN]
    refine forall₂_congr fun b _ => ?_
    have hb := NAt_loopD hd b
    have hw1 := hw.ext [List.replicate b true]
    have hw1' := hw'.ext [List.replicate b true]
    have hd1 := len_snoc hd (List.replicate b true) rfl
    rw [tr_ballN (NAt_eNH (T := T) hw1)]
    refine forall₂_congr fun c _ => ?_
    have hc := NAt_loopD hd1 c
    have hb2 := hb.ext [List.replicate c true]
    have hw2 := hw1.ext [List.replicate c true]
    have hw2' := hw1'.ext [List.replicate c true]
    have hd2 := len_snoc (d' := xs.length + 2) hd1 (List.replicate c true) rfl
    simp only [tr_bimp, tr_band, tr_biff, tr_eDm (T := T) hw2 hb2, tr_eDm (T := T) hw2' hb2,
      tr_eDm (T := T) hw2 hc, tr_eDm (T := T) hw2' hc, tr_eO1 hw2 hb2 hc, tr_eO1 hw2' hb2 hc,
      tr_eO2 hw2 hb2 hc, tr_eO2 hw2' hb2 hc, tr_eS2 hw2 hb2 hc, tr_eS2 hw2' hb2 hc,
      tr_ballN (NAt_eK0H (T := T) hw2),
      tr_eFstD (len_snoc (d' := xs.length + 3) hd2 (List.replicate _ true) rfl)
        (hw2.ext [List.replicate _ true]) (NAt_loopD hd2 _),
      tr_eRV (hw2.ext [List.replicate _ true]) (NAt_loopD hd2 _)
        (hb2.ext [List.replicate _ true]) (hc.ext [List.replicate _ true]),
      tr_eRV (hw2'.ext [List.replicate _ true]) (NAt_loopD hd2 _)
        (hb2.ext [List.replicate _ true]) (hc.ext [List.replicate _ true])]
  · rw [tr_ballN hN]
    refine forall₂_congr fun b _ => ?_
    have hb := NAt_loopD hd b
    have hw1 := hw.ext [List.replicate b true]
    have hw1' := hw'.ext [List.replicate b true]
    have hd1 := len_snoc hd (List.replicate b true) rfl
    simp only [tr_bimp, tr_band, tr_biff, tr_eDm (T := T) hw1 hb, tr_eDm (T := T) hw1' hb,
      tr_ballN (NAt_eNH (T := T) hw1),
      tr_eWs (hw1.ext [List.replicate _ true]) (hb.ext [List.replicate _ true])
        (NAt_loopD hd1 _),
      tr_eWs (hw1'.ext [List.replicate _ true]) (hb.ext [List.replicate _ true])
        (NAt_loopD hd1 _),
      tr_eDm (T := T) (hw1.ext [List.replicate _ true]) (NAt_loopD hd1 _),
      tr_eDm (T := T) (hw1'.ext [List.replicate _ true]) (NAt_loopD hd1 _)]
  · rw [tr_ballN hN]
    refine forall₂_congr fun b _ => ?_
    have hb := NAt_loopD hd b
    have hw1 := hw.ext [List.replicate b true]
    have hw1' := hw'.ext [List.replicate b true]
    have ha1 := ha.ext [List.replicate b true]
    have ha1' := ha'.ext [List.replicate b true]
    simp only [tr_bimp, tr_band, tr_bnot, ne_eq, tr_eDm (T := T) hw1 hb,
      tr_eDm (T := T) hw1' hb, tr_eO2 hw1 ha1 hb, tr_eO2 hw1 hb ha1, tr_eO2 hw1' ha1' hb,
      tr_eO2 hw1' hb ha1', tr_beqnN hb ha1']
  · rw [tr_ballN hN]
    refine forall₂_congr fun b _ => ?_
    have hb := NAt_loopD hd b
    have hw1 := hw.ext [List.replicate b true]
    have hw1' := hw'.ext [List.replicate b true]
    have ha1 := ha.ext [List.replicate b true]
    have ha1' := ha'.ext [List.replicate b true]
    simp only [tr_bimp, tr_band, tr_bnot, ne_eq, tr_eDm (T := T) hw1 hb,
      tr_eDm (T := T) hw1' hb, tr_eO2 hw1 hb ha1, tr_eO2 hw1' hb ha1', tr_beqnN hb ha1']
  · rw [forall_extreme]
    refine and_congr ?_ ?_ <;>
    · simp only [eG4b]
      rw [tr_ballN hN]
      refine forall₂_congr fun b _ => ?_
      have hb := NAt_loopD hd b
      have hw1 := hw.ext [List.replicate b true]
      have hw1' := hw'.ext [List.replicate b true]
      have ha1' := ha'.ext [List.replicate b true]
      have hd1 := len_snoc hd (List.replicate b true) rfl
      simp only [tr_bimp, tr_band, tr_bor, tr_biff, tr_blt, tr_eDm (T := T) hw1 hb,
        tr_eDm (T := T) hw1' hb, tr_eBB (T := T) hw1 hb, tr_eBB (T := T) hw1' hb,
        tr_beqnN hb ha1', tr_eTpEq hd1 hw1 hw1' hb hw1 hb,
        nv_add, (NAt_eMH (T := T) hw1).at0, nv_num,
        nv_cntS (NAt_eNH (T := T) hw1) _ (fun c _ => tr_band.trans (and_congr
          (tr_band.trans (and_congr (tr_bor.trans (or_congr
            (tr_eBB (T := T) (hw1.ext _) (NAt_loopD hd1 c))
            (tr_beqnN (NAt_loopD hd1 c) (ha1'.ext _))))
          (tr_eTpEq (len_snoc (d' := xs.length + 2) hd1 (List.replicate c true) rfl)
            (hw1.ext _) (hw1.ext _) (NAt_loopD hd1 c) (hw1.ext _) (hb.ext _))))
          (tr_eStv (hw1.ext _) (NAt_loopD hd1 c) (hb.ext _))))]
  · rw [forall_extreme]
    refine and_congr ?_ ?_ <;>
    · simp only [eG4a]
      rw [tr_ballN hN]
      refine forall₂_congr fun b _ => ?_
      have hb := NAt_loopD hd b
      have hw1 := hw.ext [List.replicate b true]
      have hw1' := hw'.ext [List.replicate b true]
      have ha1' := ha'.ext [List.replicate b true]
      have hd1 := len_snoc hd (List.replicate b true) rfl
      simp only [tr_bimp, tr_band, tr_bor, tr_biff, tr_blt, tr_eDm (T := T) hw1 hb,
        tr_eDm (T := T) hw1' hb, tr_eBB (T := T) hw1 hb, tr_eBB (T := T) hw1' hb,
        tr_beqnN hb ha1', tr_eTpEq hd1 hw1 hw1 hb hw1' hb,
        nv_add, (NAt_eMH (T := T) hw1).at0, nv_num,
        nv_cntS (NAt_eNH (T := T) hw1) _ (fun c _ => tr_band.trans (and_congr
          (tr_band.trans (and_congr (tr_bor.trans (or_congr
            (tr_eBB (T := T) (hw1'.ext _) (NAt_loopD hd1 c))
            (tr_beqnN (NAt_loopD hd1 c) (ha1'.ext _))))
          (tr_eTpEq (len_snoc (d' := xs.length + 2) hd1 (List.replicate c true) rfl)
            (hw1.ext _) (hw1'.ext _) (NAt_loopD hd1 c) (hw1'.ext _) (hb.ext _))))
          (tr_eStv (hw1'.ext _) (NAt_loopD hd1 c) (hb.ext _))))]

end

/-! ### Writing a line into the memory -/

open Classical in
/-- The five bits of a name: the domain and the four sets `B^{δ,η}`. -/
noncomputable def elemBits (ℓ : Line ℕ ℕ ℕ) (n : ℕ) : Word :=
  [decide (n ∈ ℓ.dom), decide (n ∈ ℓ.B .below .min), decide (n ∈ ℓ.B .below .max),
    decide (n ∈ ℓ.B .above .min), decide (n ∈ ℓ.B .above .max)]

open Classical in
/-- The bits of a pair of names: the two orders, the successor, the witnesses and every
occurrence of a predicate. -/
noncomputable def pairBits (occs : List (ℕ × ℕ)) (ℓ : Line ℕ ℕ ℕ) (b c : ℕ) : Word :=
  [decide (ℓ.str.ord (.le 1) b c), decide (ℓ.str.ord (.le 2) b c),
    decide (ℓ.str.ord (.succ 2) b c), decide (c ∈ ℓ.wst b)] ++
    (List.range occs.length).map (fun j => decide (relOcc ℓ (occs.getD j (0, 0)) b c))

/-- The bits of a line with `N` names. -/
noncomputable def encD (N : ℕ) (occs : List (ℕ × ℕ)) (ℓ : Line ℕ ℕ ℕ) : Word :=
  (List.range N).flatMap (elemBits ℓ) ++
    (List.range (N * N)).flatMap (fun q => pairBits occs ℓ (q / N) (q % N))

/-- The memory storing the run `y`, the word `A` and the line. -/
noncomputable def encM (y A : Word) (N : ℕ) (occs : List (ℕ × ℕ)) (ℓ : Line ℕ ℕ ℕ) : Word :=
  pair y (pair A (pair (List.replicate ℓ.a true) (encD N occs ℓ)))

/-- An entry of a concatenation of blocks of equal length. -/
theorem getD_flatMap_range (g : ℕ → Word) {E n i f : ℕ} (hg : ∀ i, (g i).length = E)
    (hi : i < n) (hf : f < E) :
    ((List.range n).flatMap g).getD (i * E + f) false = (g i).getD f false := by
  have h := take_drop_flatten E ((List.range n).map g) (fun x hx => by
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
    exact hg j) i
  rw [List.flatMap_def]
  have h2 : (((List.range n).map g).flatten.drop (i * E)).getD f false =
      ((((List.range n).map g).flatten.drop (i * E)).take E).getD f false := by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hf]
  rw [h, List.getD_eq_getElem?_getD, List.getElem?_drop] at h2
  rw [List.getD_eq_getElem?_getD, h2]
  simp [hi]

/-- The number of bits of a line. -/
theorem length_encD (N : ℕ) (occs : List (ℕ × ℕ)) (ℓ : Line ℕ ℕ ℕ) :
    (encD N occs ℓ).length = 5 * N + N * N * (4 + occs.length) := by
  simp [encD, List.length_flatMap, elemBits, pairBits, Nat.mul_comm]
  left; omega

/-- The bits of a name. -/
theorem bitD_enc {W : Word} {N : ℕ} {occs : List (ℕ × ℕ)} {ℓ : Line ℕ ℕ ℕ}
    (hD : DOf W = encD N occs ℓ) {n f : ℕ} (hn : n < N) (hf : f < 5) :
    bitD W (5 * n + f) ↔ (elemBits ℓ n).getD f false = true := by
  have hl : ((List.range N).flatMap (elemBits ℓ)).length = 5 * N := by
    simp [List.length_flatMap, elemBits, Nat.mul_comm]
  rw [bitD, hD, encD, List.getD_append _ _ _ _ (by rw [hl]; omega), Nat.mul_comm,
    getD_flatMap_range (E := 5) _ (fun _ => rfl) hn hf]

/-- The bits of a pair of names. -/
theorem pb_enc {T : Procedure} {W : Word} {N : ℕ} {occs : List (ℕ × ℕ)} {ℓ : Line ℕ ℕ ℕ}
    (hD : DOf W = encD N occs ℓ) (hN : NOf T W = N) (hK : K0Of T W = occs.length)
    {b c f : ℕ} (hb : b < N) (hc : c < N) (hf : f < 4 + occs.length) :
    pb T W b c f ↔ (pairBits occs ℓ b c).getD f false = true := by
  have hl : ((List.range N).flatMap (elemBits ℓ)).length = 5 * N := by
    simp [List.length_flatMap, elemBits, Nat.mul_comm]
  have hq : b * N + c < N * N := by nlinarith
  have hdiv : (b * N + c) / N = b := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hc, zero_add]
  have hmod : (b * N + c) % N = c := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc]
  rw [pb, hN, hK, bitD, hD, encD, List.getD_append_right _ _ _ _ (by rw [hl]; omega),
    hl, Nat.add_sub_cancel_left,
    getD_flatMap_range (fun q => pairBits occs ℓ (q / N) (q % N))
      (fun q => by simp [pairBits]; omega) hq hf, hdiv, hmod]

/-- The bit of an occurrence of a predicate at a pair. -/
theorem pairBits_rel (occs : List (ℕ × ℕ)) (ℓ : Line ℕ ℕ ℕ) (x y : ℕ) {j : ℕ}
    (hj : j < occs.length) :
    (pairBits occs ℓ x y).getD (4 + j) false = true ↔ relOcc ℓ (occs.getD j (0, 0)) x y := by
  classical
  rw [show 4 + j = j + 1 + 1 + 1 + 1 by omega]
  simp [pairBits, List.getD_eq_getElem?_getD, hj]

/-- The view of the memory storing a line represents the line. -/
theorem rep_enc {T : Procedure} {W : Word} {occs : List (ℕ × ℕ)} {m : ℕ} {χ : Formula ℕ ℕ}
    {χs : Fin m → Formula ℕ ℕ} {ℓ : Line ℕ ℕ ℕ} (hH : HdF (bitsHd T W) occs χ χs)
    (hD : DOf W = encD (NOf T W) occs ℓ) (ha : (aOf W).length = ℓ.a)
    (hbin : ∀ j < K0Of T W, (binOf T W j ↔ (occs.getD j (0, 0)).2 = 2))
    (hB : ∀ δ η, ℓ.B δ η ⊆ ℓ.dom) (hw : ∀ b ∈ ℓ.dom, ℓ.wst b ⊆ ℓ.dom)
    (hs : SmallL (bitsHd T W) ℓ)
    (he0 : ∀ b ∈ ℓ.dom, ∀ c ∈ ℓ.dom, evalAt T W 0 b c ↔ ℓ.str.Sat (asg b c) χ)
    (hes : ∀ t : Fin m, ∀ b ∈ ℓ.dom, ∀ c ∈ ℓ.dom,
      evalAt T W (t + 1) b c ↔ ℓ.str.Sat (asg b c) (χs t)) :
    Rep (bitsHd T W) occs χ χs (bitsView T W) ℓ := by
  have hK : K0Of T W = occs.length := hH.K0
  have hNL : NOf T W = 2 * LOf T W + 1 := rfl
  have hlt : ∀ n ∈ ℓ.dom, n < NOf T W := fun n hn => by
    have := (hs.2 n hn).2
    simp only [bitsHd] at this
    omega
  have hbit : ∀ n < NOf T W, ∀ f < 5,
      (bitD W (5 * n + f) ↔ (elemBits ℓ n).getD f false = true) :=
    fun n hn f hf => bitD_enc hD hn hf
  have hpb : ∀ b ∈ ℓ.dom, ∀ c ∈ ℓ.dom, ∀ f < 4 + occs.length,
      (pb T W b c f ↔ (pairBits occs ℓ b c).getD f false = true) :=
    fun b hb c hc f hf => pb_enc hD rfl hK (hlt b hb) (hlt c hc) hf
  have hdm : ∀ n, n ∈ ℓ.dom ↔ n < NOf T W ∧ bitD W (5 * n) := by
    intro n
    constructor
    · intro hn
      refine ⟨hlt n hn, ?_⟩
      have := (hbit n (hlt n hn) 0 (by omega)).2
      simpa [elemBits, hn] using this
    · rintro ⟨hn, hb⟩
      have := (hbit n hn 0 (by omega)).1 (by simpa using hb)
      simpa [elemBits] using this
  refine ⟨ha, hdm, fun δ η n => ?_, fun b hb c => ?_, fun b hb c hc => ?_,
    fun b hb c hc => ?_, fun b hb c hc => ?_, fun j hj _ b hb c hc => ?_,
    fun b hb c hc => he0 b hb c hc, fun t b hb c hc => hes t b hb c hc⟩
  · constructor
    · intro hn
      have hn' := hlt n (hB δ η hn)
      refine ⟨hn', ?_⟩
      cases δ <;> cases η <;>
        exact (hbit n hn' _ (by simp [offB])).2 (by simpa [elemBits, offB] using hn)
    · rintro ⟨hn, hb⟩
      cases δ <;> cases η <;>
        simpa [elemBits, offB] using (hbit n hn _ (by simp [offB])).1 hb
  · constructor
    · intro hc
      have hc' := hw b hb hc
      refine ⟨hlt c hc', ?_⟩
      exact (hpb b hb c hc' 3 (by omega)).2 (by simpa [pairBits] using hc)
    · rintro ⟨hcN, hc⟩
      have hb' := hlt b hb
      have := (pb_enc hD rfl hK hb' hcN (f := 3) (by omega)).1 hc
      simpa [pairBits] using this
  · show pb T W b c 0 ↔ _
    rw [hpb b hb c hc 0 (by omega)]; simp [pairBits]
  · show pb T W b c 1 ↔ _
    rw [hpb b hb c hc 1 (by omega)]; simp [pairBits]
  · show pb T W b c 2 ↔ _
    rw [hpb b hb c hc 2 (by omega)]; simp [pairBits]
  · have hj' : j < occs.length := by rw [← hK]; exact hj
    show pb T W b (if binOf T W j then c else b) (4 + j) ↔ _
    by_cases hbj : binOf T W j
    · rw [if_pos hbj, hpb b hb c hc _ (by omega), pairBits_rel _ _ _ _ hj']
    · rw [if_neg hbj, hpb b hb b hb _ (by omega), pairBits_rel _ _ _ _ hj']
      have h2 : (occs.getD j (0, 0)).2 ≠ 2 := fun h => hbj ((hbin j hj).2 h)
      simp only [relOcc, if_neg h2]

/-! ### Facts on the sentence in Scott normal form -/

/-- Without constants, all terms are variables. -/
theorem varTerms_of_consts {φ : Formula ℕ ℕ} (h : φ.consts = ∅) : VarTerms φ := by
  intro α hα t ht
  rcases t with v | k
  · exact ⟨v, rfl⟩
  · have hk : k ∈ φ.consts := ⟨α, hα, ⟨Term.const k, ht, rfl⟩⟩
    rw [h] at hk
    exact absurd hk (Set.notMem_empty k)

/-- A subformula by atoms inherits the terms and the symbols. -/
theorem sub_props {φ ψ : Formula ℕ ℕ} (h : φ.atoms ⊆ ψ.atoms) (hv : VarTerms ψ)
    (hO : ψ.ordSyms ⊆ O) : VarTerms φ ∧ φ.ordSyms ⊆ O :=
  ⟨fun α hα => hv α (h hα), fun _ ⟨s, t, ho⟩ => hO ⟨s, t, h ho⟩⟩

/-- The occurrence of a predicate atom of the sentence. -/
theorem occ_of_atom {ψ : Formula ℕ ℕ} {P : ℕ} {ts : List (Term ℕ)}
    (h : Atom.rel P ts ∈ ψ.atoms) : (P, ts.length) ∈ occList ψ :=
  mem_occList.2 ⟨ts, h, rfl⟩

section
variable {T : Procedure} {W : Word} {ψ : Formula ℕ ℕ}

/-- The number of occurrences. -/
theorem K0_eq (hu : uOf T W = code ψ) : K0Of T W = (occList ψ).length := by
  rw [K0Of, hu, dec_code, count_rel_tokens]

/-- The key of an occurrence. -/
theorem keyAt_eq (hu : uOf T W = code ψ) (hc : ψ.CountingFree) (hv : VarTerms ψ) {j : ℕ}
    (hj : j < (occList ψ).length) :
    keyAt T W j = kwM (code ψ).length (occList ψ)[j] := by
  rw [keyAt, WkOf, hu, ksW_code ψ hc hv, key_at _ _ _ hj]

/-- Keys of occurrences are equal exactly if the occurrences are. -/
theorem key_inj (hub : ∀ p ∈ ψ.preds, p.2 = 1 ∨ p.2 = 2) {p q : ℕ × ℕ}
    (hp : p ∈ occList ψ) (hq : q ∈ occList ψ) :
    kwM (code ψ).length p = kwM (code ψ).length q ↔ p = q := by
  have hl : (tokens ψ).length ≤ (code ψ).length := by rw [length_code_eq_five_mul]; omega
  exact kwM_inj (hub p (mem_occList.1 hp)) (hub q (mem_occList.1 hq))
    ((bits_lt_of_mem_occList hp).le.trans hl) ((bits_lt_of_mem_occList hq).le.trans hl)

/-- The first bit of a key says whether the occurrence has two terms. -/
theorem binOf_eq (hu : uOf T W = code ψ) (hc : ψ.CountingFree) (hv : VarTerms ψ) {j : ℕ}
    (hj : j < (occList ψ).length) :
    binOf T W j ↔ ((occList ψ).getD j (0, 0)).2 = 2 := by
  rw [binOf, keyAt_eq hu hc hv hj, List.getD_eq_getElem _ _ hj]
  simp [kwM]

/-- The first occurrences, read off the keys. -/
theorem fst_iff (hu : uOf T W = code ψ) (hc : ψ.CountingFree) (hv : VarTerms ψ)
    (hub : ∀ p ∈ ψ.preds, p.2 = 1 ∨ p.2 = 2) {j : ℕ} (hj : j < (occList ψ).length) :
    (∀ j' < j, keyAt T W j' ≠ keyAt T W j) ↔
      ∀ j' < j, (occList ψ)[j']? ≠ (occList ψ)[j]? := by
  refine forall₂_congr fun j' hj' => ?_
  have hj'' : j' < (occList ψ).length := by omega
  rw [keyAt_eq hu hc hv hj, keyAt_eq hu hc hv hj'', Ne, Ne,
    key_inj hub (List.getElem_mem hj'') (List.getElem_mem hj),
    List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hj'', Option.some.injEq]

/-- The number of first occurrences is the number of predicates. -/
theorem nFirst_eq (hu : uOf T W = code ψ) (hc : ψ.CountingFree) (hv : VarTerms ψ)
    (hub : ∀ p ∈ ψ.preds, p.2 = 1 ∨ p.2 = 2) :
    nFirst T W = (occList ψ).toFinset.card := by
  rw [nFirst, card_toFinset_eq_firsts, K0_eq hu]
  congr 1
  refine List.filter_congr fun j hj => ?_
  rw [List.mem_range] at hj
  exact decide_eq_decide.2 (fst_iff hu hc hv hub hj)

/-- The cores, read off the output. -/
theorem coreWd_eq {m : ℕ} {χ : Formula ℕ ℕ} {χs : Fin m → Formula ℕ ℕ}
    (hu : uOf T W = code (scott χ χs)) (hχ : χ.QuantifierFree)
    (hχs : ∀ i, (χs i).QuantifierFree) :
    dec (coreWd T W 0) = tokens χ ∧
      ∀ t : Fin m, dec (coreWd T W (t + 1)) = tokens (χs t) := by
  obtain ⟨-, -, h0, hs⟩ := shape_complete χ χs hχ hχs
  refine ⟨?_, fun t => ?_⟩
  · simp only [coreWd, coreW, dec_bits, sW, pairFst_pair, pairSnd_pair, hu,
      dec_code, List.length_replicate]
    exact h0
  · simp only [coreWd, coreW, dec_bits, sW, pairFst_pair, pairSnd_pair, hu,
      dec_code, List.length_replicate]
    exact hs t

/-- The header read off a line word is that of the sentence in Scott normal form. -/
theorem hdf_of {m : ℕ} {χ : Formula ℕ ℕ} {χs : Fin m → Formula ℕ ℕ}
    (hA : Nat.bits (AOf W).length = List.replicate (nFirst T W) false ++ [true])
    (hu : uOf T W = code (scott χ χs)) (hnf : IsNormalForm O χ χs) (hm : mOf T W = m) :
    HdF (bitsHd T W) (occList (scott χ χs)) χ χs := by
  have hc : (scott χ χs).CountingFree := hnf.2.2.1.2
  have hv : VarTerms (scott χ χs) := varTerms_of_consts hnf.2.2.2.1
  have hub := hnf.2.2.2.2
  have hAl : (AOf W).length = (oneTypes O (scott χ χs)).ncard := by
    rw [ncard_oneTypes hnf.2.2.2.1 (by rw [preds_eq]; exact Finset.finite_toSet _), preds_eq,
      Set.ncard_coe_finset, ← nFirst_eq hu hc hv hub]
    exact nat_bits_injective (by rw [hA, NexptimeClosure.bits_two_pow])
  refine ⟨hnf, rfl, K0_eq hu, fun j hj => ?_, hm, ?_, rfl⟩
  · rw [show (bitsHd T W).K0 = K0Of T W from rfl, K0_eq hu] at hj
    exact fst_iff hu hc hv hub hj
  · show LOf T W = boundL χ χs
    rw [LOf, boundL, boundM, hm, hAl]

end

/-! ### One line: the view of a line word and the line it represents -/

/-- A list of one or two variables. -/
theorem vars_cases {vs : List Var} (h : vs.length = 1 ∨ vs.length = 2) :
    (∃ v, vs = [v]) ∨ ∃ v₁ v₂, vs = [v₁, v₂] := by
  rcases h with h | h
  · exact Or.inl (List.length_eq_one_iff.1 h)
  · exact Or.inr (List.length_eq_two.1 h)

/-- An occurrence of a predicate at the names of the variables. -/
theorem relOcc_vs (ℓ : Line ℕ ℕ ℕ) (P b c : ℕ) {vs : List Var}
    (hl : vs.length = 1 ∨ vs.length = 2) (B : Prop) [Decidable B] (hB : B ↔ vs.length = 2) :
    relOcc ℓ (P, vs.length) (if vs.head? = some .y then c else b)
        (if B then (if vs.tail.head? = some .y then c else b)
          else (if vs.head? = some .y then c else b)) ↔
      ℓ.str.rel P (vs.map (asg b c)) := by
  rcases vars_cases hl with ⟨v, rfl⟩ | ⟨v₁, v₂, rfl⟩
  · have : ¬ B := fun h => absurd (hB.1 h) (by simp)
    simp only [relOcc, this, if_false, List.length_singleton, List.head?_cons,
      Option.some.injEq, List.map_cons, List.map_nil, asg_y]
    simp
  · have : B := hB.2 rfl
    simp only [relOcc, this, if_true, List.length_cons, List.length_nil, List.head?_cons,
      List.tail_cons, Option.some.injEq, List.map_cons, List.map_nil, asg_y]

section
variable {T : Procedure} {W : Word} {m : ℕ} {χ : Formula ℕ ℕ} {χs : Fin m → Formula ℕ ℕ}

/-- The arities and the keys of the occurrences of the sentence. -/
theorem key_facts (hnf : IsNormalForm O χ χs) (hu : uOf T W = code (scott χ χs)) {P : ℕ}
    {vs : List Var} (hα : Atom.rel P (vs.map Term.var) ∈ (scott χ χs).atoms) :
    (P, vs.length) ∈ occList (scott χ χs) ∧ (vs.length = 1 ∨ vs.length = 2) ∧
      ∀ j < K0Of T W, (keyAt T W j = kwM (uOf T W).length (P, vs.length) ↔
        (occList (scott χ χs)).getD j (0, 0) = (P, vs.length)) ∧
        (binOf T W j ↔ ((occList (scott χ χs)).getD j (0, 0)).2 = 2) := by
  have hc : (scott χ χs).CountingFree := hnf.2.2.1.2
  have hv : VarTerms (scott χ χs) := varTerms_of_consts hnf.2.2.2.1
  have hub := hnf.2.2.2.2
  have hp : (P, vs.length) ∈ occList (scott χ χs) := by simpa using occ_of_atom hα
  refine ⟨hp, hub _ (mem_occList.1 hp), fun j hj => ?_⟩
  rw [K0_eq hu] at hj
  refine ⟨?_, binOf_eq hu hc hv hj⟩
  rw [keyAt_eq hu hc hv hj, hu, key_inj hub (List.getElem_mem hj) hp,
    List.getD_eq_getElem _ _ hj]

/-- The condition of a predicate is its truth in the line read off the view. -/
theorem relCond_decL (hH : HdF (bitsHd T W) (occList (scott χ χs)) χ χs)
    (hu : uOf T W = code (scott χ χs)) {b c P : ℕ} {vs : List Var}
    (hα : Atom.rel P (vs.map Term.var) ∈ (scott χ χs).atoms) :
    RelCond T W b c P vs ↔
      (decL (bitsHd T W) (occList (scott χ χs)) (bitsView T W)).str.rel P
        (vs.map (asg b c)) := by
  obtain ⟨-, hl, hk⟩ := key_facts hH.nf hu hα
  simp only [RelCond, decL]
  refine exists_congr fun j => and_congr_right fun hj => and_congr_right fun _ => ?_
  obtain ⟨hkey, hbin⟩ := hk j hj
  rw [hkey, Prod.ext_iff, List.length_map]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨h1, h2, ?_⟩
    rcases vars_cases hl with ⟨v, rfl⟩ | ⟨v₁, v₂, rfl⟩
    · have : ¬ binOf T W j := fun h => by rw [hbin, h2] at h; simp at h
      simp only [this, if_false, List.head?_cons, Option.some.injEq, asg_y] at h3
      simpa [bitsView, this] using h3
    · have : binOf T W j := by rw [hbin, h2]; rfl
      simp only [this, if_true, List.head?_cons, List.tail_cons, Option.some.injEq,
        asg_y] at h3
      simpa [bitsView, this] using h3
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨h1, h2⟩, ?_⟩
    rcases vars_cases hl with ⟨v, rfl⟩ | ⟨v₁, v₂, rfl⟩
    · have : ¬ binOf T W j := fun h => by rw [hbin, h2] at h; simp at h
      simp only [this, if_false, List.head?_cons, Option.some.injEq, asg_y]
      simpa [bitsView, this] using h3
    · have : binOf T W j := by rw [hbin, h2]; rfl
      simp only [this, if_true, List.head?_cons, List.tail_cons, Option.some.injEq, asg_y]
      simpa [bitsView, this] using h3

/-- The orders and the successor of the line read off the view are the bits. -/
theorem ordAt_decL (H : Hd) (occs : List (ℕ × ℕ)) (b c : ℕ) :
    OrdAt T W (decL H occs (bitsView T W)).str b c := fun x y _ _ => by
  simp [decL, bitsView]

/-- Soundness for one line: the view of a line word represents the line read off it. -/
theorem line_sound (hH : HdF (bitsHd T W) (occList (scott χ χs)) χ χs)
    (hu : uOf T W = code (scott χ χs)) :
    Rep (bitsHd T W) (occList (scott χ χs)) χ χs (bitsView T W)
      (decL (bitsHd T W) (occList (scott χ χs)) (bitsView T W)) := by
  have hnf := hH.nf
  have hc : (scott χ χs).CountingFree := hnf.2.2.1.2
  have hv : VarTerms (scott χ χs) := varTerms_of_consts hnf.2.2.2.1
  have hO : (scott χ χs).ordSyms ⊆ O := hnf.2.2.1.1.2
  obtain ⟨h0, hs⟩ := coreWd_eq hu hnf.1 hnf.2.1
  refine rep_decL hH _ (fun j hj h2 b c c' => ?_) (fun b c => ?_) (fun t b c => ?_)
  · have hj' : j < (occList (scott χ χs)).length := by
      rw [← K0_eq hu]; exact hj
    have : ¬ binOf T W j := fun hb => h2 ((binOf_eq hu hc hv hj').1 hb)
    simp [bitsView, this]
  · obtain ⟨hv0, hO0⟩ := sub_props (FormulaFacts.atoms_chi χ χs) hv hO
    exact evalAt_iff h0 hnf.1 hv0 hO0 _ (ordAt_decL _ _ b c)
      (fun P vs hα => relCond_decL hH hu (FormulaFacts.atoms_chi χ χs hα))
  · obtain ⟨hv0, hO0⟩ := sub_props (FormulaFacts.atoms_chis χ χs t) hv hO
    exact evalAt_iff (hs t) (hnf.2.1 t) hv0 hO0 _ (ordAt_decL _ _ b c)
      (fun P vs hα => relCond_decL hH hu (FormulaFacts.atoms_chis χ χs t hα))

/-- Completeness for one line: the view of the memory storing a line represents it. -/
theorem line_complete {ℓ : Line ℕ ℕ ℕ} (hH : HdF (bitsHd T W) (occList (scott χ χs)) χ χs)
    (hu : uOf T W = code (scott χ χs))
    (hD : DOf W = encD (NOf T W) (occList (scott χ χs)) ℓ) (ha : (aOf W).length = ℓ.a)
    (hl : IsProcessingLine χ χs ℓ) (hs : SmallL (bitsHd T W) ℓ) :
    Rep (bitsHd T W) (occList (scott χ χs)) χ χs (bitsView T W) ℓ := by
  have hnf := hH.nf
  have hc : (scott χ χs).CountingFree := hnf.2.2.1.2
  have hv : VarTerms (scott χ χs) := varTerms_of_consts hnf.2.2.2.1
  have hO : (scott χ χs).ordSyms ⊆ O := hnf.2.2.1.1.2
  have hub := hnf.2.2.2.2
  have hK := K0_eq hu
  obtain ⟨h0, hs'⟩ := coreWd_eq hu hnf.1 hnf.2.1
  have hlt : ∀ x ∈ ℓ.dom, x < NOf T W := fun x hx => by
    have := (hs.2 x hx).2
    simp only [bitsHd] at this
    rw [NOf]; omega
  have hpb : ∀ x ∈ ℓ.dom, ∀ y ∈ ℓ.dom, ∀ f < 4 + (occList (scott χ χs)).length,
      (pb T W x y f ↔ (pairBits (occList (scott χ χs)) ℓ x y).getD f false = true) :=
    fun x hx y hy f hf => pb_enc hD rfl hK (hlt x hx) (hlt y hy) hf
  have hord : ∀ b ∈ ℓ.dom, ∀ c ∈ ℓ.dom, OrdAt T W ℓ.str b c := by
    intro b hb c hc' x y hx hy
    have hx' : x ∈ ℓ.dom := by rcases hx with rfl | rfl <;> assumption
    have hy' : y ∈ ℓ.dom := by rcases hy with rfl | rfl <;> assumption
    rw [hpb x hx' y hy' 0 (by omega), hpb x hx' y hy' 1 (by omega),
      hpb x hx' y hy' 2 (by omega)]
    classical
    simp [pairBits]
  have hrel : ∀ b ∈ ℓ.dom, ∀ c ∈ ℓ.dom, ∀ P (vs : List Var),
      Atom.rel P (vs.map Term.var) ∈ (scott χ χs).atoms →
        (RelCond T W b c P vs ↔ ℓ.str.rel P (vs.map (asg b c))) := by
    intro b hb c hc' P vs hα
    obtain ⟨hp, hl2, hk⟩ := key_facts hnf hu hα
    have hi1 : (if vs.head? = some .y then c else b) ∈ ℓ.dom := by split_ifs <;> assumption
    have hbit : ∀ j < K0Of T W, ∀ x ∈ ℓ.dom, ∀ y ∈ ℓ.dom,
        (pb T W x y (4 + j) ↔ relOcc ℓ ((occList (scott χ χs)).getD j (0, 0)) x y) := by
      intro j hj x hx y hy
      rw [hK] at hj
      rw [hpb x hx y hy (4 + j) (by omega), pairBits_rel _ _ _ _ hj]
    constructor
    · rintro ⟨j, hj, -, hkey, hpj⟩
      obtain ⟨hkj, hbj⟩ := hk j hj
      have hocc := hkj.1 hkey
      rw [hbit j hj _ hi1 _ (by split_ifs <;> assumption), hocc] at hpj
      exact (relOcc_vs ℓ P b c hl2 _ (by rw [hbj, hocc])).1 hpj
    · intro hr
      obtain ⟨j, hj, hjp, hfirst⟩ := exists_first _ hp
      have hj' : j < K0Of T W := by rw [hK]; exact hj
      obtain ⟨hkj, hbj⟩ := hk j hj'
      have hocc : (occList (scott χ χs)).getD j (0, 0) = (P, vs.length) := by
        rw [List.getD_eq_getElem?_getD, hjp]; rfl
      refine ⟨j, hj', (fst_iff hu hc hv hub hj).2 hfirst, hkj.2 hocc, ?_⟩
      rw [hbit j hj' _ hi1 _ (by split_ifs <;> assumption), hocc]
      exact (relOcc_vs ℓ P b c hl2 _ (by rw [hbj, hocc])).2 hr
  refine rep_enc hH hD ha (fun j hj => ?_) hl.B_sub
    (fun b hb => (hl.wst_sub b hb).trans Set.sdiff_subset) hs
    (fun b hb c hc' => ?_) (fun t b hb c hc' => ?_)
  · rw [hK] at hj
    exact binOf_eq hu hc hv hj
  · obtain ⟨hv0, hO0⟩ := sub_props (FormulaFacts.atoms_chi χ χs) hv hO
    exact evalAt_iff h0 hnf.1 hv0 hO0 _ (hord b hb c hc')
      (fun P vs hα => hrel b hb c hc' P vs (FormulaFacts.atoms_chi χ χs hα))
  · obtain ⟨hv0, hO0⟩ := sub_props (FormulaFacts.atoms_chis χ χs t) hv hO
    exact evalAt_iff (hs' t) (hnf.2.1 t) hv0 hO0 _ (hord b hb c hc')
      (fun P vs hα => hrel b hb c hc' P vs (FormulaFacts.atoms_chis χ χs t hα))

end

/-! ### Chains -/

/-- A property passed along a chain holds on all of it. -/
theorem chain_all {α : Type} {R : α → α → Prop} {P : α → Prop}
    (hstep : ∀ c d, R c d → P c → P d) :
    ∀ (a : α) (l : List α), P a → (a :: l).IsChain R → ∀ c ∈ a :: l, P c
  | a, [], ha, _, c, hc => by rw [List.mem_singleton] at hc; exact hc ▸ ha
  | a, b :: l, ha, h, c, hc => by
    rw [List.isChain_cons_cons] at h
    rcases List.mem_cons.1 hc with rfl | hc
    · exact ha
    · exact chain_all hstep b l (hstep a b h.1 ha) h.2 c hc

/-- Consecutive members of a chain are related. -/
theorem chain_get {α : Type} {R : α → α → Prop} :
    ∀ (l : List α), l.IsChain R → ∀ i c d, l[i]? = some c → l[i + 1]? = some d → R c d
  | [], _, i, c, d, h, _ => by simp at h
  | [_], _, i, c, d, _, h' => by simp at h'
  | a :: b :: l, h, i, c, d, h1, h2 => by
    rw [List.isChain_cons_cons] at h
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, zero_add,
        List.getElem?_cons_succ] at h1 h2
      subst h1 h2
      exact h.1
    | succ i => exact chain_get (b :: l) h.2 i c d (by simpa using h1) (by simpa using h2)

/-- A list whose consecutive members are related is a chain. -/
theorem isChain_of_get {α : Type} {R : α → α → Prop} :
    ∀ (l : List α), (∀ i c d, l[i]? = some c → l[i + 1]? = some d → R c d) → l.IsChain R
  | [], _ => List.IsChain.nil
  | [a], _ => List.IsChain.singleton a
  | a :: b :: l, h => List.IsChain.cons_cons (h 0 a b rfl rfl)
      (isChain_of_get (b :: l) fun i c d h1 h2 => h (i + 1) c d h1 h2)

/-! ### The three tests -/

/-- The first line word of a step. -/
def lw1 (z : Word) : Word := pair (pairFst z) (pairFst (pairSnd z))

/-- The second line word of a step. -/
def lw2 (z : Word) : Word := pair (pairFst z) (pairSnd (pairSnd z))

/-- The first line word is computable in polynomial time. -/
theorem polyTime_lw1 : PolyTime lw1 :=
  polyTime_pair polyTime_pairFst (polyTime_pairFst_comp polyTime_pairSnd)

/-- The second line word is computable in polynomial time. -/
theorem polyTime_lw2 : PolyTime lw2 :=
  polyTime_pair polyTime_pairFst (polyTime_pairSnd_comp polyTime_pairSnd)

/-- The expression of the start test. -/
def eTI (T : Procedure) : Ex :=
  band (eHdr T (.var 0) 1) (band (eValid T (.var 0) 1) (eInit T (.var 0) 1))

/-- The expression of the step test. -/
def eTS (T : Procedure) : Ex :=
  band (eHdr T (.app lw1 polyTime_lw1 (.var 0)) 1)
  (band (eHdr T (.app lw2 polyTime_lw2 (.var 0)) 1)
  (band (.eqw (eY (.app lw1 polyTime_lw1 (.var 0))) (eY (.app lw2 polyTime_lw2 (.var 0))))
  (band (.eqw (eA (.app lw1 polyTime_lw1 (.var 0))) (eA (.app lw2 polyTime_lw2 (.var 0))))
  (band (eValid T (.app lw1 polyTime_lw1 (.var 0)) 1)
  (band (eValid T (.app lw2 polyTime_lw2 (.var 0)) 1)
    (eGlue T (.app lw1 polyTime_lw1 (.var 0)) (.app lw2 polyTime_lw2 (.var 0)) 1))))))

/-- The expression of the final test. -/
def eTF (T : Procedure) : Ex := band (eHdr T (.var 0) 1) (eFinal T (.var 0) 1)

/-- The start test. -/
def tI (T : Procedure) (z : Word) : Bool := decide (Tr (eTI T) (enc [z]))

/-- The step test. -/
def tS (T : Procedure) (z : Word) : Bool := decide (Tr (eTS T) (enc [z]))

/-- The final test. -/
def tF (T : Procedure) (z : Word) : Bool := decide (Tr (eTF T) (enc [z]))

/-- The input word as the first variable. -/
theorem WAt_z (z : Word) : WAt (.var 0) [z] z := WAt_var (xs := [z]) (i := 0) (by simp)

/-- The start test accepts a valid initial line. -/
theorem tI_iff (T : Procedure) (z : Word) :
    tI T z = true ↔ HdrP T z ∧ ValidV (bitsHd T z) (bitsView T z) ∧
      InitV (bitsHd T z) (bitsView T z) := by
  have h1 : Tr (eHdr T (.var 0) 1) (enc [z]) ↔ HdrP T z := tr_eHdr (WAt_z z)
  have h2 : Tr (eValid T (.var 0) 1) (enc [z]) ↔ ValidV (bitsHd T z) (bitsView T z) :=
    tr_eValid (WAt_z z)
  have h3 : Tr (eInit T (.var 0) 1) (enc [z]) ↔ InitV (bitsHd T z) (bitsView T z) :=
    tr_eInit (WAt_z z)
  rw [tI, decide_eq_true_iff, eTI, tr_band, tr_band, h1, h2, h3]

/-- The final test accepts a final line. -/
theorem tF_iff (T : Procedure) (z : Word) :
    tF T z = true ↔ HdrP T z ∧ FinalV (bitsHd T z) (bitsView T z) := by
  have h1 : Tr (eHdr T (.var 0) 1) (enc [z]) ↔ HdrP T z := tr_eHdr (WAt_z z)
  have h2 : Tr (eFinal T (.var 0) 1) (enc [z]) ↔ FinalV (bitsHd T z) (bitsView T z) :=
    tr_eFinal (WAt_z z)
  rw [tF, decide_eq_true_iff, eTF, tr_band, h1, h2]

/-- The step test accepts two valid glued lines of the same run. -/
theorem tS_iff (T : Procedure) (z : Word) :
    tS T z = true ↔ HdrP T (lw1 z) ∧ HdrP T (lw2 z) ∧ yOf (lw1 z) = yOf (lw2 z) ∧
      AOf (lw1 z) = AOf (lw2 z) ∧ ValidV (bitsHd T (lw1 z)) (bitsView T (lw1 z)) ∧
      ValidV (bitsHd T (lw2 z)) (bitsView T (lw2 z)) ∧
      GlueV (bitsHd T (lw1 z)) (bitsView T (lw1 z)) (bitsView T (lw2 z)) := by
  have hw1 : WAt (.app lw1 polyTime_lw1 (.var 0)) [z] (lw1 z) := WAt_app (WAt_z z)
  have hw2 : WAt (.app lw2 polyTime_lw2 (.var 0)) [z] (lw2 z) := WAt_app (WAt_z z)
  have h1 : Tr (eHdr T (.app lw1 polyTime_lw1 (.var 0)) 1) (enc [z]) ↔ HdrP T (lw1 z) :=
    tr_eHdr hw1
  have h2 : Tr (eHdr T (.app lw2 polyTime_lw2 (.var 0)) 1) (enc [z]) ↔ HdrP T (lw2 z) :=
    tr_eHdr hw2
  have h5 : Tr (eValid T (.app lw1 polyTime_lw1 (.var 0)) 1) (enc [z]) ↔
      ValidV (bitsHd T (lw1 z)) (bitsView T (lw1 z)) := tr_eValid hw1
  have h6 : Tr (eValid T (.app lw2 polyTime_lw2 (.var 0)) 1) (enc [z]) ↔
      ValidV (bitsHd T (lw2 z)) (bitsView T (lw2 z)) := tr_eValid hw2
  have h7 : Tr (eGlue T (.app lw1 polyTime_lw1 (.var 0)) (.app lw2 polyTime_lw2 (.var 0)) 1)
      (enc [z]) ↔ GlueV (bitsHd T (lw1 z)) (bitsView T (lw1 z)) (bitsView T (lw2 z)) :=
    tr_eGlue hw1 hw2
  have hy1 := WAt_eY hw1 []
  have hy2 := WAt_eY hw2 []
  have hA1 := WAt_eA hw1 []
  have hA2 := WAt_eA hw2 []
  rw [List.append_nil] at hy1 hy2 hA1 hA2
  rw [tS, decide_eq_true_iff, eTS, tr_band, tr_band, tr_band, tr_band, tr_band, tr_band,
    h1, h2, h5, h6, h7, tr_eqw, tr_eqw, hy1, hy2, hA1, hA2]

/-- The line words of a step. -/
theorem lw_pair (v c d : Word) : lw1 (pair v (pair c d)) = pair v c ∧
    lw2 (pair v (pair c d)) = pair v d := by
  simp [lw1, lw2]

/-- The header depends only on the output and on the word of the types. -/
theorem bitsHd_congr {T : Procedure} {W W' : Word} (hu : uOf T W = uOf T W')
    (hA : AOf W = AOf W') : bitsHd T W = bitsHd T W' := by
  simp only [bitsHd, NOf, LOf, mOf, K0Of, keyAt, WkOf, hu, hA]

/-- The word of the types is not longer than the bound. -/
theorem A_le_L (T : Procedure) (W : Word) : (AOf W).length ≤ LOf T W := by
  have : (AOf W).length ≤ 4 * (mOf T W + 1) * (AOf W).length :=
    Nat.le_mul_of_pos_left _ (by positivity)
  unfold LOf
  omega

/-- The arithmetic of the bound on the memory. -/
theorem bound_arith (Y S L A a D K : ℕ) (hA : A ≤ L) (ha : a < 2 * L + 1) (hK : K ≤ S)
    (hD : D = 5 * (2 * L + 1) + (2 * L + 1) * (2 * L + 1) * (4 + K)) (hL : 3 ≤ L) :
    2 * Y + (2 * A + (2 * a + D + 1) + 1) + 1 ≤ (Y + S + L + 1) ^ 6 := by
  set X := Y + S + L + 1 with hX
  have hX4 : 4 ≤ X := by omega
  have h1 : 2 * L + 1 ≤ 2 * X := by omega
  have h2 : 4 + K ≤ 2 * X := by omega
  have h3 : (2 * L + 1) * (2 * L + 1) * (4 + K) ≤ 2 * X * (2 * X) * (2 * X) :=
    Nat.mul_le_mul (Nat.mul_le_mul h1 h1) h2
  have h5 : X ≤ X ^ 3 := Nat.le_self_pow (by norm_num) X
  have h6 : 64 ≤ X ^ 3 := by
    calc 64 = 4 ^ 3 := by norm_num
      _ ≤ X ^ 3 := Nat.pow_le_pow_left hX4 3
  have h7 : 64 * X ^ 3 ≤ X ^ 3 * X ^ 3 := Nat.mul_le_mul_right _ h6
  have h8 : X ^ 6 = X ^ 3 * X ^ 3 := by ring
  rw [h8]
  subst hD
  nlinarith

/-- Soundness: an accepting run of the three tests gives a run of the procedure with output in
Scott normal form and a satisfied sequence of small lines, and every memory is short. -/
theorem sound_core (T : Procedure) (v : Word) (cs : List Word)
    (hacc : ExpspaceMembership.Accepts (tI T) (tS T) (tF T) v cs) :
    ∃ (φ : Formula ℕ ℕ) (y : Word) (m : ℕ) (χ : Formula ℕ ℕ) (χs : Fin m → Formula ℕ ℕ),
      ExpspaceMembership.NormalFormRun T v φ y χ χs ∧
      (∃ ls : List (Line ℕ ℕ ℕ), Satisfied χ χs ls ∧ ExpspaceMembership.Small χ χs ls) ∧
      ∀ c ∈ cs, c.length ≤ (y.length + (scott χ χs).size + boundL χ χs + 1) ^ 6 := by
  obtain ⟨hne, hI, hch, hF⟩ := hacc
  obtain ⟨c₀, rest, rfl⟩ := List.exists_cons_of_ne_nil hne
  rw [List.head_cons, tI_iff] at hI
  obtain ⟨hh0, hv0, hi0⟩ := hI
  -- every memory has a header, a valid line, and the run and types of the first
  have hall := chain_all (R := fun c d => tS T (pair v (pair c d)) = true)
    (P := fun c => HdrP T (pair v c) ∧ ValidV (bitsHd T (pair v c)) (bitsView T (pair v c)) ∧
      yOf (pair v c) = yOf (pair v c₀) ∧ AOf (pair v c) = AOf (pair v c₀))
    (fun c d hS hc => by
      rw [tS_iff, (lw_pair v c d).1, (lw_pair v c d).2] at hS
      obtain ⟨-, hh2, hyy, hAA, -, hv2, -⟩ := hS
      exact ⟨hh2, hv2, hyy.symm.trans hc.2.2.1, hAA.symm.trans hc.2.2.2⟩)
    c₀ rest ⟨hh0, hv0, rfl, rfl⟩ hch
  -- the sentence in Scott normal form
  obtain ⟨φ, hgφ, hoφ, hcφ⟩ := (codeTest_iff _ _ _).1 hh0.v
  obtain ⟨ψ, hgψ, hoψ, hcψ⟩ := (codeTest_iff _ _ _).1 hh0.u
  rw [good_countingFree_iff] at hgφ
  rw [good_unaryBinary_iff] at hgψ
  have ht : dec (uOf T (pair v c₀)) = tokens ψ := by rw [← hcψ, dec_code]
  obtain ⟨χ, χs, hq, hqs, hts, -, -⟩ := shape_sound hh0.sh
  have hψ : ψ = scott χ χs := tokens_injective (ht.symm.trans hts)
  subst hψ
  have hnf : IsNormalForm O χ χs := ⟨hq, hqs, ⟨⟨hgψ.1, hoψ⟩, hgψ.2.1 rfl⟩, hgψ.2.2⟩
  have hu0 : uOf T (pair v c₀) = code (scott χ χs) := hcψ.symm
  have hH0 := hdf_of hh0.A hu0 hnf rfl
  set H := bitsHd T (pair v c₀) with hHdef
  set occs := occList (scott χ χs)
  have hHc : ∀ c ∈ c₀ :: rest, bitsHd T (pair v c) = H ∧ uOf T (pair v c) = code (scott χ χs) :=
    fun c hc => by
      have hu : uOf T (pair v c) = uOf T (pair v c₀) := by
        simp only [uOf, pairFst_pair, (hall c hc).2.2.1]
      exact ⟨bitsHd_congr hu (hall c hc).2.2.2, hu.trans hu0⟩
  -- the lines read off the memories
  have hline : ∀ c ∈ c₀ :: rest,
      Rep H occs χ χs (bitsView T (pair v c)) (decL H occs (bitsView T (pair v c))) ∧
      IsProcessingLine χ χs (decL H occs (bitsView T (pair v c))) ∧
      SmallL H (decL H occs (bitsView T (pair v c))) := fun c hc => by
    obtain ⟨hHc', huc⟩ := hHc c hc
    have hHc'' : HdF (bitsHd T (pair v c)) occs χ χs := by rw [hHc']; exact hH0
    have hR := line_sound hHc'' huc
    rw [hHc'] at hR
    have hV := (hall c hc).2.1
    rw [hHc'] at hV
    exact ⟨hR, (valid_iff hH0 hR).1 hV⟩
  set dl : Word → Line ℕ ℕ ℕ := fun c => decL H occs (bitsView T (pair v c)) with hdl
  refine ⟨φ, yOf (pair v c₀), numEx (dec (uOf T (pair v c₀))), χ, χs, ?_,
    ⟨(c₀ :: rest).map dl, ?_, ?_⟩, ?_⟩
  · refine ⟨⟨⟨hgφ.1, hoφ⟩, hgφ.2⟩, by simpa using hcφ, ?_, ?_, hnf⟩
    · have := hh0.run
      simp only [pairFst_pair] at this
      exact this
    · rw [← hu0]
      simp [Procedure.output, uOf]
  · refine ⟨by simp, fun ℓ hℓ => ?_, fun ℓ h => ?_, fun ℓ h => ?_, fun i ℓ ℓ' h1 h2 => ?_⟩
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hℓ
      exact (hline c hc).2.1
    · simp only [List.map_cons, List.head?_cons, Option.some.injEq] at h
      subst h
      have hR := (hline c₀ List.mem_cons_self).1
      exact (init_iff hR (hline c₀ List.mem_cons_self).2.1.a_mem).1 hi0
    · rw [List.getLast?_map, List.getLast?_eq_some_getLast hne] at h
      simp only [Option.map_some, Option.some.injEq] at h
      subst h
      have hmem := List.getLast_mem hne
      rw [tF_iff] at hF
      obtain ⟨-, hfin⟩ := hF
      rw [(hHc _ hmem).1] at hfin
      exact (final_iff (hline _ hmem).1 (hline _ hmem).2.1.a_mem).1 hfin
    · rw [List.getElem?_map] at h1 h2
      obtain ⟨c, hc1, rfl⟩ := Option.map_eq_some_iff.1 h1
      obtain ⟨d, hd1, rfl⟩ := Option.map_eq_some_iff.1 h2
      have hS := chain_get _ hch i c d hc1 hd1
      have hcm := List.mem_of_getElem? hc1
      have hdm := List.mem_of_getElem? hd1
      rw [tS_iff, (lw_pair v c d).1, (lw_pair v c d).2] at hS
      obtain ⟨-, -, -, -, -, -, hg⟩ := hS
      rw [(hHc c hcm).1] at hg
      exact (glue_iff hH0 (hline c hcm).1 (hline d hdm).1 (hline c hcm).2.1
        (hline d hdm).2.1).1 hg
  · intro ℓ hℓ
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hℓ
    have hs := (hline c hc).2.2
    unfold SmallL at hs
    rw [hH0.L] at hs
    exact hs
  · intro c hc
    obtain ⟨hhc, hvc, hyc, hAc⟩ := hall c hc
    obtain ⟨hHc', -⟩ := hHc c hc
    have hshape := hhc.shape
    rw [cOf, pairSnd_pair] at hshape
    have hD := hhc.D
    have ha := hvc.aN
    rw [hHc'] at ha
    have hNc : NOf T (pair v c) = NOf T (pair v c₀) := congrArg Hd.N hHc'
    have hKc : K0Of T (pair v c) = K0Of T (pair v c₀) := congrArg Hd.K0 hHc'
    have hL0 : LOf T (pair v c₀) = boundL χ χs := hH0.L
    have hK0 : K0Of T (pair v c₀) = occs.length := hH0.K0
    have hAL := A_le_L T (pair v c₀)
    rw [hNc, hKc] at hD
    rw [hshape, Lax434930Proofs.Certificates.pair_length, Lax434930Proofs.Certificates.pair_length,
      Lax434930Proofs.Certificates.pair_length, hyc, hAc]
    have hNe : NOf T (pair v c₀) = 2 * boundL χ χs + 1 := by rw [NOf, hL0]
    have ha' : (aOf (pair v c)).length < 2 * boundL χ χs + 1 := by
      have : (bitsView T (pair v c)).a = (aOf (pair v c)).length := rfl
      rw [← hNe]; rw [this] at ha; exact ha
    rw [hNe, hK0] at hD
    exact bound_arith _ _ _ _ _ _ _ (hL0 ▸ hAL) ha' (length_occList_le_size _) hD
      (by unfold boundL; omega)

/-- Completeness: a run of the procedure with output in Scott normal form and a satisfied
sequence of small lines give an accepting run of the three tests. -/
theorem complete_core (T : Procedure) (v : Word) (φ : Formula ℕ ℕ) (y : Word) {m : ℕ}
    (χ : Formula ℕ ℕ) (χs : Fin m → Formula ℕ ℕ) (ls : List (Line ℕ ℕ ℕ))
    (hrun : ExpspaceMembership.NormalFormRun T v φ y χ χs) (hsat : Satisfied χ χs ls)
    (hsm : ExpspaceMembership.Small χ χs ls) :
    ∃ cs : List Word, ExpspaceMembership.Accepts (tI T) (tS T) (tF T) v cs := by
  obtain ⟨hφ, hcode, hry, hout, hnf⟩ := hrun
  have hc : (scott χ χs).CountingFree := hnf.2.2.1.2
  have hv : VarTerms (scott χ χs) := varTerms_of_consts hnf.2.2.2.1
  have hub := hnf.2.2.2.2
  set occs := occList (scott χ χs)
  set A := List.replicate (oneTypes O (scott χ χs)).ncard true with hAdef
  set N := 2 * boundL χ χs + 1
  set E : Line ℕ ℕ ℕ → Word := fun ℓ => encM y A N occs ℓ with hE
  -- the parts of the line word of a line
  have hparts : ∀ ℓ, pairFst (pair v (E ℓ)) = v ∧ yOf (pair v (E ℓ)) = y ∧
      AOf (pair v (E ℓ)) = A ∧ aOf (pair v (E ℓ)) = List.replicate ℓ.a true ∧
      DOf (pair v (E ℓ)) = encD N occs ℓ ∧ cOf (pair v (E ℓ)) = E ℓ := fun ℓ => by
    simp [hE, encM, yOf, AOf, aOf, DOf, cOf]
  have hu : ∀ ℓ, uOf T (pair v (E ℓ)) = code (scott χ χs) := fun ℓ => by
    rw [uOf, (hparts ℓ).1, (hparts ℓ).2.1, ← hout]
    rfl
  have hsc := shape_complete χ χs hnf.1 hnf.2.1
  have hm : ∀ ℓ, mOf T (pair v (E ℓ)) = m := fun ℓ => by
    rw [mOf, hu, dec_code, hsc.1]
  have hAb : ∀ ℓ, Nat.bits (AOf (pair v (E ℓ))).length =
      List.replicate (nFirst T (pair v (E ℓ))) false ++ [true] := fun ℓ => by
    rw [(hparts ℓ).2.2.1, hAdef, List.length_replicate,
      ncard_oneTypes hnf.2.2.2.1 (by rw [preds_eq]; exact Finset.finite_toSet _), preds_eq,
      Set.ncard_coe_finset, nFirst_eq (hu ℓ) hc hv hub, NexptimeClosure.bits_two_pow]
  have hH : ∀ ℓ, HdF (bitsHd T (pair v (E ℓ))) occs χ χs := fun ℓ =>
    hdf_of (hAb ℓ) (hu ℓ) hnf (hm ℓ)
  have hN : ∀ ℓ, NOf T (pair v (E ℓ)) = N := fun ℓ => by
    have h1 := (hH ℓ).N
    have h2 := (hH ℓ).L
    simp only [bitsHd] at h1 h2
    rw [h1, h2]
  have hHd : ∀ ℓ ℓ', bitsHd T (pair v (E ℓ)) = bitsHd T (pair v (E ℓ')) := fun ℓ ℓ' =>
    bitsHd_congr ((hu ℓ).trans (hu ℓ').symm)
      ((hparts ℓ).2.2.1.trans (hparts ℓ').2.2.1.symm)
  have hdr : ∀ ℓ, HdrP T (pair v (E ℓ)) := fun ℓ => by
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hparts ℓ
    refine ⟨?_, ?_, ?_, ?_, ?_, hAb ℓ, ?_⟩
    · rw [h6, h2, h3, h4, h5]
      rfl
    · rw [h1]
      exact (codeTest_iff _ _ _).2 ⟨φ, good_countingFree_iff.2 ⟨hφ.1.1, hφ.2⟩, hφ.1.2, hcode⟩
    · rw [h1, h2]
      exact hry
    · rw [hu ℓ]
      exact (codeTest_iff _ _ _).2 ⟨scott χ χs,
        good_unaryBinary_iff.2 ⟨hnf.2.2.1.1.1, fun _ => hc, hnf.2.2.2⟩, hnf.2.2.1.1.2, rfl⟩
    · rw [hu ℓ, dec_code]
      exact hsc.2.1
    · rw [h5, length_encD, hN ℓ, K0_eq (hu ℓ)]
  have hsmall : ∀ ℓ ∈ ls, SmallL (bitsHd T (pair v (E ℓ))) ℓ := fun ℓ hℓ => by
    unfold SmallL
    rw [(hH ℓ).L]
    exact hsm ℓ hℓ
  have hrep : ∀ ℓ ∈ ls, Rep (bitsHd T (pair v (E ℓ))) occs χ χs (bitsView T (pair v (E ℓ))) ℓ :=
    fun ℓ hℓ => line_complete (hH ℓ) (hu ℓ) (by rw [hN ℓ]; exact (hparts ℓ).2.2.2.2.1)
      (by rw [(hparts ℓ).2.2.2.1, List.length_replicate]) (hsat.lines ℓ hℓ) (hsmall ℓ hℓ)
  have hvalid : ∀ ℓ ∈ ls, ValidV (bitsHd T (pair v (E ℓ))) (bitsView T (pair v (E ℓ))) :=
    fun ℓ hℓ => (valid_iff (hH ℓ) (hrep ℓ hℓ)).2 ⟨hsat.lines ℓ hℓ, hsmall ℓ hℓ⟩
  have hne : ls.map E ≠ [] := by simpa using hsat.nonempty
  refine ⟨ls.map E, hne, ?_, ?_, ?_⟩
  · rw [List.head_map, tI_iff]
    have hℓ := List.head_mem hsat.nonempty
    refine ⟨hdr _, hvalid _ hℓ, (init_iff (hrep _ hℓ) (hsat.lines _ hℓ).a_mem).2
      (hsat.initial _ (List.head?_eq_some_head hsat.nonempty))⟩
  · refine isChain_of_get _ fun i c d h1 h2 => ?_
    rw [List.getElem?_map] at h1 h2
    obtain ⟨ℓ, hl1, rfl⟩ := Option.map_eq_some_iff.1 h1
    obtain ⟨ℓ', hl2, rfl⟩ := Option.map_eq_some_iff.1 h2
    have hm1 := List.mem_of_getElem? hl1
    have hm2 := List.mem_of_getElem? hl2
    rw [tS_iff, (lw_pair v (E ℓ) (E ℓ')).1, (lw_pair v (E ℓ) (E ℓ')).2]
    have hR' := hrep ℓ' hm2
    rw [hHd ℓ' ℓ] at hR'
    refine ⟨hdr ℓ, hdr ℓ', (hparts ℓ).2.1.trans (hparts ℓ').2.1.symm,
      (hparts ℓ).2.2.1.trans (hparts ℓ').2.2.1.symm, hvalid ℓ hm1, hvalid ℓ' hm2, ?_⟩
    exact (glue_iff (hH ℓ) (hrep ℓ hm1) hR' (hsat.lines ℓ hm1) (hsat.lines ℓ' hm2)).2
      (hsat.glue i ℓ ℓ' hl1 hl2)
  · rw [List.getLast_map, tF_iff]
    have hℓ := List.getLast_mem hsat.nonempty
    exact ⟨hdr _, (final_iff (hrep _ hℓ) (hsat.lines _ hℓ).a_mem).2
      (hsat.final _ (List.getLast?_eq_some_getLast hsat.nonempty))⟩

end Step3

end ExpspaceMembership

/-- The algorithm, for the normal-form procedure `T`, stated by its effect. There are three
tests `I`, `S` and `F` computable in polynomial time and a number `K` with three properties.
First, every accepting run on an input `v` yields a sentence of the fragment with code `v`,
a run of `T` on `v` whose output is a sentence in Scott normal form, and, for this sentence,
a sequence of lines with at most `L` elements named in `{1, …, 2L}` that satisfies the gluing
rules. Second, every such sentence, run of `T` and sequence of lines yields an accepting run
on `v`. Third, a word of an accepting run on `v` has at most `(|y| + |ψ| + L + 1) ^ K` bits,
for a run `y` of `T` on `v` whose output is the code of a sentence `ψ` in Scott normal form
with bound `L` (in the statement, `ψ` is `scott χ χs`, and `φ` is the sentence with code `v`).

Not in the paper: the three tests run in time polynomial in the length of their input, and
the bound of the third part has room for the guessed run `y` of `T` in the memory. The paper
says only that the conditions are checked and that all runs halt in exponential space.

Not in the paper: an encoding of the algorithm, which this statement does not fix. The memory
is a word that stores the guessed run of `T` and the last guessed line. The start test accepts
the memory after the first guess: the input is the code of a sentence of the fragment, the
stored run is a run of `T` on it whose output is a sentence in Scott normal form, and the
stored line is an initial processing line for this sentence with at most `L` elements named
in `{1, …, 2L}`. The step test accepts two consecutive contents of the memory: both store the
same run, the new line is a processing line with at most `L` elements named in `{1, …, 2L}`,
and the two lines satisfy (G1)–(G4). The final test accepts a memory whose line is final.

Paper: "We guess an initial line~$\lambda_1$ and, given~$\lambda_i$, a
line~$\lambda_{i+1}$, each with at most $\rmL$~elements named
in~$\set{1,\ldots,2\rmL}$,
check~\ref{cond:validity}--\ref{cond:witnesses}
and~\ref{cond:succession}--\ref{cond:update}, and forget~$\lambda_i$.
We accept at a final line"
and, for its third part: "where
$s \in 2^{O(|\varphi|)}$ bits store a line"
(the number of bits is polynomial in the length of the run, the size of the sentence in
Scott normal form and `L`; the bound `2^{O(|φ|)}` follows with `ExpspaceMembership.step4`).
The guessed run of `T` in all three parts is the guess of the first sentence: "we guess a run
of the normal-form procedure in Fact~\ref{fact:scott}".
Paper uses: none -/
theorem ExpspaceMembership.step3 (T : Procedure) :
    ∃ (I S F : Word → Bool) (K : ℕ),
      PolyTime (fun z => [I z]) ∧ PolyTime (fun z => [S z]) ∧ PolyTime (fun z => [F z]) ∧
      (∀ (v : Word) (cs : List Word), ExpspaceMembership.Accepts I S F v cs →
        ∃ (φ : Formula ℕ ℕ) (y : Word) (m : ℕ) (χ : Formula ℕ ℕ) (χs : Fin m → Formula ℕ ℕ),
          ExpspaceMembership.NormalFormRun T v φ y χ χs ∧
          ∃ ls : List (Line ℕ ℕ ℕ), Satisfied χ χs ls ∧ ExpspaceMembership.Small χ χs ls) ∧
      (∀ (v : Word) (φ : Formula ℕ ℕ) (y : Word) (m : ℕ) (χ : Formula ℕ ℕ)
          (χs : Fin m → Formula ℕ ℕ) (ls : List (Line ℕ ℕ ℕ)),
        ExpspaceMembership.NormalFormRun T v φ y χ χs → Satisfied χ χs ls →
          ExpspaceMembership.Small χ χs ls →
          ∃ cs : List Word, ExpspaceMembership.Accepts I S F v cs) ∧
      (∀ (v : Word) (cs : List Word), ExpspaceMembership.Accepts I S F v cs →
        ∃ (φ : Formula ℕ ℕ) (y : Word) (m : ℕ) (χ : Formula ℕ ℕ) (χs : Fin m → Formula ℕ ℕ),
          ExpspaceMembership.NormalFormRun T v φ y χ χs ∧
          ∀ c ∈ cs, c.length ≤ (y.length + (scott χ χs).size + boundL χ χs + 1) ^ K) := by
  refine ⟨ExpspaceMembership.tI T, ExpspaceMembership.tS T, ExpspaceMembership.tF T, 6,
    ExpspaceMembership.polyTime_test _, ExpspaceMembership.polyTime_test _,
    ExpspaceMembership.polyTime_test _, fun v cs h => ?_,
    fun v φ y m χ χs ls h1 h2 h3 => ExpspaceMembership.complete_core T v φ y χ χs ls h1 h2 h3,
    fun v cs h => ?_⟩
  · obtain ⟨φ, y, m, χ, χs, h1, h2, -⟩ := ExpspaceMembership.sound_core T v cs h
    exact ⟨φ, y, m, χ, χs, h1, h2⟩
  · obtain ⟨φ, y, m, χ, χs, h1, -, h3⟩ := ExpspaceMembership.sound_core T v cs h
    exact ⟨φ, y, m, χ, χs, h1, h3⟩

/-- The bound `L` on the number of elements of a line is at most `2 ^ (c₁ * |φ|)`, for a
constant `c₁` chosen before the sentence `φ` in Scott normal form. With the bound of the
algorithm on the number of bits of its memory, which is polynomial in the length of the
guessed run, in `|φ|` and in `L`, this is the claim that exponentially many bits store a line.

Paper: "and reject after $2^s$~lines, where
$s \in 2^{O(|\varphi|)}$ bits store a line:"
Its first clause, "and reject after $2^s$~lines", is not asserted here: it is part of
`ExpspaceMembership.step7`, which quotes it again and whose machine counts the rounds.
The sentence cites no result by number; it rests on the bound on `L` stated with
its definition.
Paper uses: Lax238815.LineBound.bound_exponential -/
theorem ExpspaceMembership.step4 :
    ∃ c₁ : ℕ, ∀ (m : ℕ) (χ : Formula ℕ ℕ) (χs : Fin m → Formula ℕ ℕ), IsNormalForm O χ χs →
      boundL χ χs ≤ 2 ^ (c₁ * (scott χ χs).size) := by
  obtain ⟨c₁, h⟩ := Lax238815.LineBound.bound_exponential
  exact ⟨c₁, fun _ χ χs hnf => (h χ χs hnf).2⟩

/-- A sentence in Scott normal form with a finite model has a sequence of processing lines
that satisfies the gluing rules, each line with at most `L` elements named in `{1, …, 2L}`.

Paper: "By Lemmas~\ref{lem:sat-implies-lines} and~\ref{lem:lines-imply-sat}, some run
accepts if and only if $\varphi$ has a finite model."
Paper uses: Lax238815.SatImpliesLines.sat_implies_lines -/
theorem ExpspaceMembership.step5 {m : ℕ} (χ : Formula ℕ ℕ) (χs : Fin m → Formula ℕ ℕ)
    (hφ : IsNormalForm O χ χs) :
    FinSat O (scott χ χs) →
      ∃ ls : List (Line ℕ ℕ ℕ), Satisfied χ χs ls ∧ ExpspaceMembership.Small χ χs ls := by
  exact Lax238815.SatImpliesLines.sat_implies_lines χ χs hφ

/-- A sentence in Scott normal form with a sequence of processing lines that satisfies the
gluing rules has a finite model.

Paper: "By Lemmas~\ref{lem:sat-implies-lines} and~\ref{lem:lines-imply-sat}, some run
accepts if and only if $\varphi$ has a finite model."
Paper uses: Lax238815.LinesImplySat.lines_imply_sat -/
theorem ExpspaceMembership.step6 {m : ℕ} (χ : Formula ℕ ℕ) (χs : Fin m → Formula ℕ ℕ)
    (hφ : IsNormalForm O χ χs) (ls : List (Line ℕ ℕ ℕ)) :
    Satisfied χ χs ls → FinSat O (scott χ χs) := by
  exact Lax238815.LinesImplySat.lines_imply_sat χ χs hφ ls

/-- `a + b + 2 ^ e + 1 ≤ 2 ^ (a + b + e + 1)`. -/
theorem ExpspaceMembership.add_pow_le (a b e : ℕ) :
    a + b + 2 ^ e + 1 ≤ 2 ^ (a + b + e + 1) := by
  have h₁ : a + b + 1 ≤ 2 ^ (a + b) := Nat.lt_two_pow_self
  have h₂ : 1 ≤ 2 ^ e := Nat.one_le_two_pow
  have h₃ : 2 ^ (a + b + e + 1) = 2 ^ (a + b) * 2 ^ e * 2 := by ring
  rw [h₃]
  nlinarith

/-- The words accepted by the algorithm, run on a translation `ρ w` of the input `w` that is
computable in polynomial time, form a language in nondeterministic exponential space. The
hypotheses are the size bound of the normal-form procedure, the three tests, the bound on the
number of bits of the memory of the algorithm, and the bound on `L`: together they bound the
memory by `2 ^ p(|w|)` for a polynomial `p`. The machine of the proof keeps only the last
word of an accepting run, guesses the next one, and counts its rounds in binary, so that all
its computations halt; a shortest accepting run repeats no word, so the count loses no
accepting run.

Paper: "and reject after $2^s$~lines, […]: the gluing rules relate only
consecutive lines, so a shortest sequence satisfying them repeats no line. […]
All runs halt in exponential~space."
The first two quoted clauses are from the third sentence of the proof and have no statement
of their own: the machine of the proof counts its rounds, and the proof shortens an accepting
run.
Not in the paper: the algorithm is run on a translation `ρ w` of the input; in the main proof,
`ρ` is the reduction of `ExpspaceMembership.step1`. The paper leaves unsaid that the swap of
the two orders keeps the algorithm in exponential space.
Paper uses: none -/
theorem ExpspaceMembership.step7 (ρ : Word → Word) (hρ : PolyTime ρ) (T : Procedure)
    (c d : ℕ)
    (hsize : ∀ φ : Formula ℕ ℕ, φ ∈ (FO2 O : Set (Formula ℕ ℕ)) → ∀ y, T.IsRun (code φ) y →
      ∃ ψ : Formula ℕ ℕ, T.output (code φ) y = code ψ ∧
        InNormalForm O ψ ∧ ψ.size ≤ c * φ.size ^ d)
    (I S F : Word → Bool) (hI : PolyTime fun z => [I z]) (hS : PolyTime fun z => [S z])
    (hF : PolyTime fun z => [F z]) (K c₁ : ℕ)
    (hbits : ∀ (v : Word) (cs : List Word), ExpspaceMembership.Accepts I S F v cs →
      ∃ (φ : Formula ℕ ℕ) (y : Word) (m : ℕ) (χ : Formula ℕ ℕ) (χs : Fin m → Formula ℕ ℕ),
        ExpspaceMembership.NormalFormRun T v φ y χ χs ∧
        ∀ c ∈ cs, c.length ≤ (y.length + (scott χ χs).size + boundL χ χs + 1) ^ K)
    (hL : ∀ (m : ℕ) (χ : Formula ℕ ℕ) (χs : Fin m → Formula ℕ ℕ), IsNormalForm O χ χs →
      boundL χ χs ≤ 2 ^ (c₁ * (scott χ χs).size)) :
    {w : Word | ∃ cs : List Word, ExpspaceMembership.Accepts I S F (ρ w) cs} ∈ NEXPSPACE := by
  obtain ⟨q, hq⟩ := PolyTimeBasics.polyTime_length_le hρ
  have hlen : ∀ (w : Word) (cs : List Word), ExpspaceMembership.Accepts I S F (ρ w) cs →
      ∀ e ∈ cs, e.length ≤ 2 ^ ((T.bound.comp q + Polynomial.C c * q ^ d +
        Polynomial.C (c₁ * c) * q ^ d + 1) * Polynomial.C K).eval w.length := by
    intro w cs hcs e he
    obtain ⟨φ, y, m, χ, χs, ⟨hφ, hv, hy, hout, hnf⟩, hb⟩ := hbits (ρ w) cs hcs
    obtain ⟨ψ, hout', -, hψ⟩ := hsize φ hφ y (hv ▸ hy)
    have hψψ : ψ = scott χ χs := CodeFacts.code_injective (hout'.symm.trans (hv ▸ hout))
    rw [hψψ] at hψ
    have hn : φ.size ≤ q.eval w.length :=
      (TokenReading.size_le_length_code φ).trans (hv ▸ hq w)
    have hsz : (scott χ χs).size ≤ c * q.eval w.length ^ d :=
      hψ.trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_left hn d))
    have hy' : y.length ≤ (T.bound.comp q).eval w.length := by
      rw [Polynomial.eval_comp]
      exact (show y.length ≤ T.bound.eval (ρ w).length from hy).trans
        (Lax434930Proofs.PolynomialComposition.eval_mono T.bound (hq w))
    have hL' : boundL χ χs ≤ 2 ^ (c₁ * c * q.eval w.length ^ d) :=
      (hL m χ χs hnf).trans (Nat.pow_le_pow_right (by norm_num)
        (by rw [mul_assoc]; exact Nat.mul_le_mul_left c₁ hsz))
    have hbase : y.length + (scott χ χs).size + boundL χ χs + 1 ≤
        2 ^ ((T.bound.comp q).eval w.length + c * q.eval w.length ^ d +
          c₁ * c * q.eval w.length ^ d + 1) :=
      (by gcongr : y.length + (scott χ χs).size + boundL χ χs + 1 ≤
        (T.bound.comp q).eval w.length + c * q.eval w.length ^ d +
          2 ^ (c₁ * c * q.eval w.length ^ d) + 1).trans
        (ExpspaceMembership.add_pow_le _ _ _)
    calc e.length ≤ (y.length + (scott χ χs).size + boundL χ χs + 1) ^ K := hb e he
      _ ≤ (2 ^ ((T.bound.comp q).eval w.length + c * q.eval w.length ^ d +
          c₁ * c * q.eval w.length ^ d + 1)) ^ K := Nat.pow_le_pow_left hbase K
      _ = 2 ^ ((T.bound.comp q + Polynomial.C c * q ^ d +
          Polynomial.C (c₁ * c) * q ^ d + 1) * Polynomial.C K).eval w.length := by
        rw [← pow_mul]
        simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow,
          Polynomial.eval_C, Polynomial.eval_one]
  have h := SpaceBridge.nexpspace_of_walk_comp ((T.bound.comp q + Polynomial.C c * q ^ d +
    Polynomial.C (c₁ * c) * q ^ d + 1) * Polynomial.C K) ρ hρ I S F hI hS hF
  have hset : {w : Word | ∃ cs : List Word, ExpspaceMembership.Accepts I S F (ρ w) cs} =
      {w : Word | ∃ cs : List Word, ∃ h : cs ≠ [],
        (∀ e ∈ cs, e.length ≤ 2 ^ ((T.bound.comp q + Polynomial.C c * q ^ d +
          Polynomial.C (c₁ * c) * q ^ d + 1) * Polynomial.C K).eval w.length) ∧
        I (pair (ρ w) (cs.head h)) = true ∧
        cs.IsChain (fun e e' => S (pair (ρ w) (pair e e')) = true) ∧
        F (pair (ρ w) (cs.getLast h)) = true} := by
    ext w
    constructor
    · rintro ⟨cs, hne, hi, hc, hf⟩
      exact ⟨cs, hne, hlen w cs ⟨hne, hi, hc, hf⟩, hi, hc, hf⟩
    · rintro ⟨cs, hne, -, hi, hc, hf⟩
      exact ⟨cs, hne, hi, hc, hf⟩
  rw [hset]
  exact h

/-- A language in nondeterministic exponential space is in exponential space.

Paper: "By Savitch's theorem~\cite{Savitch70}, this yields membership in~$\ExpSpace$."
Paper uses: Lax238815.NondeterministicSpace.nondeterministic_space -/
theorem ExpspaceMembership.step8 (A : Language) (hA : A ∈ NEXPSPACE) : A ∈ EXPSPACE := by
  exact Lax238815.NondeterministicSpace.nondeterministic_space hA

/--
---
conclusion: Lax238815.ExpspaceMembership.expspace_membership
assumptions:
  - Lax238815.Scott.scott
  - Lax238815.LineBound.bound_exponential
  - Lax238815.SatImpliesLines.sat_implies_lines
  - Lax238815.LinesImplySat.lines_imply_sat
  - Lax238815.NondeterministicSpace.nondeterministic_space
---
After the two orders are swapped, a nondeterministic algorithm guesses a run of the reduction
to Scott normal form and then a sequence of processing lines with exponentially many elements
each, line by line, checking the conditions on lines and the gluing rules and keeping only the
last line. By the two lemmas on sequences of lines some run accepts exactly if the sentence has
a finite model; all runs halt in exponential space, and Savitch's theorem gives `ExpSpace`.
-/
theorem ExpspaceMembership :
    finSatProblem {OrdSym.le 1, OrdSym.succ 1, OrdSym.le 2} ∈ EXPSPACE := by
  -- paper: "Swapping the two orders, we work with FO²[{⪯₁, ⪯₂, S₂}] instead, where the
  -- successor belongs to the vertical order ⪯₂."
  obtain ⟨ρ, hρ, hswap⟩ := Lax238815Proofs.ExpspaceMembership.step1
  -- paper: "Given a sentence, we guess a run of the normal-form procedure in Fact 2.1, with
  -- output φ."
  obtain ⟨T, c, d, hT⟩ := Lax238815Proofs.ExpspaceMembership.step2
  -- paper: "We guess an initial line λ₁ and, given λᵢ, a line λᵢ₊₁, each with at most L
  -- elements named in {1, …, 2L}, check (L1)–(L3) and (G1)–(G4), and forget λᵢ. We accept at
  -- a final line"
  obtain ⟨I, S, F, K, hI, hS, hF, hsound, hcomplete, hbits⟩ :=
    Lax238815Proofs.ExpspaceMembership.step3 T
  -- paper: "and reject after 2^s lines, where s ∈ 2^{O(|φ|)} bits store a line:"
  obtain ⟨c₁, hL⟩ := Lax238815Proofs.ExpspaceMembership.step4
  -- paper: "the gluing rules relate only consecutive lines, so a shortest sequence satisfying
  -- them repeats no line."
  -- "reject after 2^s lines" and this clause are part of ExpspaceMembership.step7 below,
  -- whose machine counts the rounds and whose proof shortens accepting runs
  -- paper: "By Lemmas 6.7 and 6.8, some run accepts if and only if φ has a finite model."
  have hlines : ∀ (m : ℕ) (χ : Formula ℕ ℕ) (χs : Fin m → Formula ℕ ℕ), IsNormalForm O χ χs →
      ((∃ ls : List (Line ℕ ℕ ℕ), Satisfied χ χs ls ∧
          Lax238815Proofs.ExpspaceMembership.Small χ χs ls) ↔ FinSat O (scott χ χs)) :=
    fun _ χ χs hnf =>
      ⟨fun ⟨ls, hls, _⟩ => Lax238815Proofs.ExpspaceMembership.step6 χ χs hnf ls hls,
        Lax238815Proofs.ExpspaceMembership.step5 χ χs hnf⟩
  -- not in the paper: with the guessed run of the normal-form procedure, some run of the
  -- algorithm on a word accepts exactly if the word is the code of a sentence of the fragment
  -- that has a finite model, by Fact 2.1
  have hruns : ∀ v : Word,
      (∃ cs : List Word, Lax238815Proofs.ExpspaceMembership.Accepts I S F v cs) ↔
        v ∈ finSatProblem O := by
    intro v
    constructor
    · rintro ⟨cs, hcs⟩
      obtain ⟨φ, y, m, χ, χs, ⟨hφ, hv, hy, hout, hnf⟩, hls⟩ := hsound v cs hcs
      have hψ : FinSat O (scott χ χs) := (hlines m χ χs hnf).mp hls
      subst hv
      exact ⟨φ, ⟨hφ, ((hT φ hφ).2).mpr ⟨y, scott χ χs, hy, hout, hψ⟩⟩, rfl⟩
    · rintro ⟨φ, ⟨hφ, hsat⟩, rfl⟩
      obtain ⟨y, ψ, hy, hout, hψ⟩ := ((hT φ hφ).2).mp hsat
      obtain ⟨ψ', hout', ⟨m, χ, χs, hnf, rfl⟩, _⟩ := (hT φ hφ).1 y hy
      have hψψ : ψ = scott χ χs := CodeFacts.code_injective (hout.symm.trans hout')
      obtain ⟨ls, hls, hsmall⟩ := (hlines m χ χs hnf).mpr (hψψ ▸ hψ)
      exact hcomplete (code φ) φ y m χ χs ls ⟨hφ, rfl, hy, hout', hnf⟩ hls hsmall
  -- paper: "All runs halt in exponential space."
  have hN : {w : Word | ∃ cs : List Word,
      Lax238815Proofs.ExpspaceMembership.Accepts I S F (ρ w) cs} ∈ NEXPSPACE :=
    Lax238815Proofs.ExpspaceMembership.step7 ρ hρ T c d (fun φ hφ => (hT φ hφ).1) I S F
      hI hS hF K c₁ hbits hL
  -- paper: "By Savitch's theorem, this yields membership in ExpSpace."
  have hE : {w : Word | ∃ cs : List Word,
      Lax238815Proofs.ExpspaceMembership.Accepts I S F (ρ w) cs} ∈ EXPSPACE :=
    Lax238815Proofs.ExpspaceMembership.step8 _ hN
  -- not in the paper: after the swap, the instances of the problem are the words that the
  -- algorithm accepts
  have hset : finSatProblem {OrdSym.le 1, OrdSym.succ 1, OrdSym.le 2} =
      {w : Word | ∃ cs : List Word,
        Lax238815Proofs.ExpspaceMembership.Accepts I S F (ρ w) cs} :=
    Set.ext fun w => (hswap w).trans (hruns (ρ w)).symm
  exact hset ▸ hE

end Lax238815Proofs
