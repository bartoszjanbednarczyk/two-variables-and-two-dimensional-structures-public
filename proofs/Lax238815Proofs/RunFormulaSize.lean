import Mathlib.Tactic
import Lax238815.RunFormulaSize
import Lax238815.PolynomialSize
import Lax238815Proofs.PolyTimeClosure
import Lax238815Proofs.PolyTimeIteration
import Lax238815Proofs.CodeFacts.Tokenizer
import Lax238815Proofs.FormulaFacts
import Lax238815Proofs.StepsOnTokens

set_option linter.unusedVariables.analyzeTactics true

/-!
# The sentence encoding runs is computable in polynomial time

The sentence `φ_{M,u}` has size polynomial in the numbers of states and of letters of `M`, in
the length of `u` and in `N`, and for a fixed machine and fixed `k` and `r` its code, with
`N = n^k + r`, is computable from `u` in polynomial time. The paper states this without proof.
The evident argument: the sentence is a conjunction of polynomially many formulas, each built
by a fixed pattern from polynomially many atoms and comparisons of depths and positions, and
the comparisons have size polynomial in `N`; a machine writes the conjuncts one after another,
counting up to `N` and up to `n`.

The second statement says two more things: the numbering of the predicate names under which
the code is taken is injective, and the code of `φ_tree`, with the same `N` and the same
numbering, is computable from `u` in polynomial time as well. Not in the paper: its two
sentences speak of `φ_{M,u}` only, and its symbols are the same in every sentence. The
numbering is fixed first (`enc`), and `φ_tree`, which is built from a fixed number of atoms
and of comparisons of the same kinds, is written by the same means.
-/

namespace Lax238815Proofs

open Lax238815.Syntax Lax238815.Machines Lax238815.RunFormula Lax238815.TreeFormula
open Lax238815.ConfigurationTree Lax238815.SentenceCodes Lax238815.PolynomialTime

/-- Not in the paper: the numbering of the predicate names under which the sentences over
`σ_enc ∪ σ_aux` are written, `Dᵢ ↦ 4i + 3`, `Cᵢ ↦ 8i + 5`, `L ↦ 0`, `↓⁺ ↦ 2`,
`A_a ↦ 24a + 1`, `Q_q ↦ 24q + 9`, `H ↦ 17`. In the paper the symbols are the same in every
sentence that uses them; which numbering stands for them is a choice of the encoding.
Paper uses: none -/
def RunFormulaSize.enc (M : ATM) : Name (Aux M) → ℕ
  | .D i => 4 * i + 3
  | .C i => 8 * i + 5
  | .L => 0
  | .desc => 2
  | .aux (.A a) => 24 * a.val + 1
  | .aux (.Q q) => 24 * q.val + 9
  | .aux .H => 17

namespace RunFormulaSize

open Polynomial
open Lax238815Proofs.PolyTimeBasics Lax238815Proofs.PolyTimeClosure
open Lax238815Proofs.PolyTimeIteration
open Lax238815Proofs.FormulaFacts
open Lax238815Proofs.CodeFacts (digit)

attribute [local instance] StepsOnTokens.tokFintype

/-! ### The size of the sentence -/

/-- Among the `N` bits of a number, numbered most significant first, the `i`-th one does not
change when the number is reduced modulo `2 ^ N`. -/
theorem msbBit_mod (N i ℓ : ℕ) (hi : i < N) :
    msbBit N i (ℓ % 2 ^ N) = msbBit N i ℓ := by
  unfold msbBit
  rw [Nat.testBit_mod_two_pow]
  have h : N - 1 - i < N := by omega
  simp [h]

/-- The formula `B(t) = ℓ` reads `ℓ` modulo `2 ^ N`. -/
theorem valEq_mod {α : Type} (N : ℕ) (B : ℕ → Name α) (ℓ : ℕ) (t : Term Empty) :
    valEq N B (ℓ % 2 ^ N) t = valEq N B ℓ t := by
  unfold valEq
  congr 1
  refine List.map_congr_left fun i hi => ?_
  rw [msbBit_mod N i ℓ (List.mem_range.1 hi)]

/-- The formula `B(t) ≥ ℓ` reads `ℓ` modulo `2 ^ N`. -/
theorem valGe_mod {α : Type} (N : ℕ) (B : ℕ → Name α) (ℓ : ℕ) (t : Term Empty) :
    valGe N B (ℓ % 2 ^ N) t = valGe N B ℓ t := by
  unfold valGe
  rw [valEq_mod]
  have hf : ((List.range N).filter fun i => !msbBit N i (ℓ % 2 ^ N)) =
      (List.range N).filter fun i => !msbBit N i ℓ :=
    List.filter_congr fun i hi => by
      rw [msbBit_mod N i ℓ (List.mem_range.1 hi)]
  rw [hf]
  congr 2
  refine List.map_congr_left fun i hi => ?_
  have hi' : i < N := List.mem_range.1 (List.mem_filter.1 hi).1
  congr 2
  refine List.map_congr_left fun j hj => ?_
  have hj' : j < N := lt_trans (List.mem_range.1 hj) hi'
  rw [msbBit_mod N j ℓ hj']

/-- The comparisons `B(t) = ℓ`, `B(s) = B(t)` and `B(t) = B(s) + 1` for `B ∈ {D, C}`, and
`C(t) ≥ ℓ`, for the number `N`, have size at most `K`. -/
def CmpBound (α : Type) (N K : ℕ) : Prop :=
  ∀ B : ℕ → Name α, B = Name.D ∨ B = Name.C → ∀ (ℓ : ℕ) (s t : Term Empty),
    (valEq N B ℓ s).size ≤ K ∧ (valGe N (Name.C : ℕ → Name α) ℓ s).size ≤ K ∧
      (valSame N B s t).size ≤ K ∧ (valSucc N B s t).size ≤ K

/-- The size of an implication. -/
theorem size_imp {ν κ : Type} (φ ψ : Formula ν κ) :
    (Formula.imp φ ψ).size = 2 + φ.size + ψ.size := by
  simp only [Formula.imp, Formula.size]
  omega

/-- The atom `s ↓⁺ t` has size `3`. -/
theorem size_desc {α : Type} (s t : Term Empty) :
    (desc s t : Fm α).size = 3 := rfl

/-- There are at most as many states of a given kind as states. -/
theorem length_statesOf_le (M : ATM) (k : StateKind) :
    (statesOf M k).length ≤ M.numStates := by
  unfold statesOf
  exact (List.length_filter_le _ _).trans (by simp)

section sizes

variable {M : ATM} {N K : ℕ}

/-- The size of `Φ₁`. -/
theorem size_phi1_le (M : ATM) :
    (phi1 M).size ≤ 4 + 5 * M.numLetters + 4 * (M.numLetters * M.numLetters) := by
  unfold phi1
  have h := size_bigOr_le ((List.finRange M.numLetters).map fun a =>
    Formula.and (letter a Term.x)
      (Formula.bigAnd (((List.finRange M.numLetters).filter fun a' => a' ≠ a).map fun a' =>
        Formula.neg (letter a' Term.x)))) (4 + 4 * M.numLetters) (by
      intro φ hφ
      obtain ⟨a, -, rfl⟩ := List.mem_map.1 hφ
      have h' := size_bigAnd_le
        (((List.finRange M.numLetters).filter fun a' => a' ≠ a).map fun a' =>
          Formula.neg (letter a' Term.x)) 3 (by
          intro ψ hψ
          obtain ⟨a', -, rfl⟩ := List.mem_map.1 hψ
          simp only [Formula.size, letter, size_unary]
          omega)
      have hl : ((List.finRange M.numLetters).filter fun a' => a' ≠ a).length ≤ M.numLetters :=
        (List.length_filter_le _ _).trans (by simp)
      rw [List.length_map] at h'
      have hsz : (letter a Term.x : Fm (Aux M)).size = 2 := rfl
      simp only [Formula.size, hsz]
      omega)
  rw [List.length_map, List.length_finRange] at h
  simp only [Formula.size]
  nlinarith

/-- The size of `Φ₂`. -/
theorem size_phi2_le (hK : CmpBound (Aux M) N K) :
    (phi2 M N).size ≤ 16 + K := by
  have h := (hK Name.D (Or.inl rfl) 0 Term.x Term.y).2.2.1
  simp only [phi2, Formula.size, size_imp, size_desc, head,
    size_unary]
  omega

/-- The size of `Φ₃`. -/
theorem size_phi3_le (M : ATM) :
    (phi3 M).size ≤ 19 + 6 * M.numStates + 7 * (M.numStates * M.numStates) := by
  unfold phi3
  have h₁ := size_bigOr_le
    ((List.finRange M.numStates).map fun q => state q Term.x) 2 (by
      intro φ hφ
      obtain ⟨q, -, rfl⟩ := List.mem_map.1 hφ
      exact le_of_eq (size_unary _ _))
  have h₂ := size_bigAnd_le
    ((List.finRange M.numStates).flatMap fun q =>
      ((List.finRange M.numStates).filter fun q' => q ≠ q').map fun q' =>
        Formula.neg (Formula.and (state q Term.x) (state q' Term.x))) 6 (by
      intro φ hφ
      obtain ⟨q, -, hφ⟩ := List.mem_flatMap.1 hφ
      obtain ⟨q', -, rfl⟩ := List.mem_map.1 hφ
      simp only [Formula.size, state, size_unary]
      omega)
  have h₃ := length_flatMap_le (fun q =>
      ((List.finRange M.numStates).filter fun q' => q ≠ q').map fun q' =>
        Formula.neg (Formula.and (state q Term.x) (state q' Term.x)))
      (List.finRange M.numStates) M.numStates (by
      intro q _
      rw [List.length_map]
      exact (List.length_filter_le _ _).trans (by simp))
  rw [List.length_map, List.length_finRange] at h₁
  rw [List.length_finRange] at h₃
  simp only [Formula.size, size_iff, head, size_unary]
  nlinarith

/-- The size of `Φ₄`. -/
theorem size_phi4_le (hK : CmpBound (Aux M) N K) :
    (phi4 M N).size ≤ 10 + 2 * K := by
  have h₁ := (hK Name.D (Or.inl rfl) 0 Term.x Term.x).1
  have h₂ := (hK Name.C (Or.inr rfl) 0 Term.x Term.x).1
  simp only [phi4, Formula.size, size_imp, head, state,
    size_unary]
  omega

/-- The size of `Φ₅`. -/
theorem size_phi5_le (hK : CmpBound (Aux M) N K)
    (u : List M.Letter) : (phi5 M u N).size ≤ 1 + 8 * u.length + 2 * (u.length * K) := by
  unfold phi5
  have h := size_bigAnd_le (List.ofFn fun i : Fin u.length =>
    Formula.all Var.x (Formula.imp
      (Formula.and (valEq N Name.D 0 Term.x) (valEq N Name.C i.val Term.x))
      (letter (u.get i) Term.x))) (7 + 2 * K) (by
      intro φ hφ
      obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hφ
      have h₁ := (hK Name.D (Or.inl rfl) 0 Term.x Term.x).1
      have h₂ := (hK Name.C (Or.inr rfl) i.val Term.x Term.x).1
      simp only [Formula.size, size_imp, letter, size_unary]
      omega)
  rw [List.length_ofFn] at h
  nlinarith

/-- The size of `Φ₆`. -/
theorem size_phi6_le (hK : CmpBound (Aux M) N K)
    (u : List M.Letter) : (phi6 M u N).size ≤ 7 + 2 * K := by
  have h₁ := (hK Name.D (Or.inl rfl) 0 Term.x Term.x).1
  have h₂ := (hK Name.C (Or.inr rfl) u.length Term.x Term.x).2.1
  simp only [phi6, Formula.size, size_imp, letter, size_unary]
  omega

/-- The size of `Down(s, t)`. -/
theorem size_down_le {α : Type} (hK : CmpBound α N K)
    (s t : Term Empty) : (down N s t : Fm α).size ≤ 5 + 2 * K := by
  have h₁ := (hK Name.D (Or.inl rfl) 0 s t).2.2.2
  have h₂ := (hK Name.C (Or.inr rfl) 0 t s).2.2.1
  simp only [down, Formula.size, size_desc]
  omega

/-- The size of `Next(s, t)`. -/
theorem size_next_le {α : Type} (hK : CmpBound α N K)
    (s t : Term Empty) : (next N s t : Fm α).size ≤ 5 + 2 * K := by
  have h₁ := (hK Name.D (Or.inl rfl) 0 s t).2.2.1
  have h₂ := (hK Name.C (Or.inr rfl) 0 s t).2.2.2
  simp only [next, Formula.size, size_desc]
  omega

/-- The size of `Φ₇`. -/
theorem size_phi7_le (hK : CmpBound (Aux M) N K) :
    (phi7 M N).size ≤ 16 + 2 * K + 14 * M.numLetters := by
  unfold phi7
  have h₁ := size_down_le hK Term.x Term.y
  have h₂ := size_bigAnd_le ((List.finRange M.numLetters).map fun a =>
    Formula.iff (letter a Term.x) (letter a Term.y)) 13 (by
      intro φ hφ
      obtain ⟨a, -, rfl⟩ := List.mem_map.1 hφ
      simp only [size_iff, letter, size_unary]
      omega)
  rw [List.length_map, List.length_finRange] at h₂
  simp only [Formula.size, size_imp, head, size_unary]
  omega

/-- The size of `Φ₈`. -/
theorem size_phi8 (M : ATM) (rej : M.State) : (phi8 M rej).size = 5 := rfl

/-- The size of `ψ_t`. -/
theorem size_psi_le (hK : CmpBound (Aux M) N K)
    (t : M.Transition) : (psi N t).size ≤ 19 + 3 * K := by
  obtain ⟨q', a', d⟩ := t
  cases d with
  | left =>
      have h₁ := (hK Name.C (Or.inr rfl) 0 Term.y Term.y).1
      have h₂ := size_next_le hK Term.x Term.y
      simp only [psi, Formula.size, size_imp, letter, head, state,
        size_unary]
      omega
  | right =>
      have h₁ := (hK Name.C (Or.inr rfl) (2 ^ N - 1) Term.y Term.y).1
      have h₂ := size_next_le hK Term.y Term.x
      simp only [psi, Formula.size, size_imp, letter, head, state,
        size_unary]
      omega

/-- The size of `A_a(x) ∧ Q_q(x) ∧ H(x) ∧ Down(x, y)`. -/
theorem size_scans_le (hK : CmpBound (Aux M) N K)
    (q : M.State) (a : M.Letter) : (scans N q a).size ≤ 14 + 2 * K := by
  have h := size_down_le hK Term.x Term.y
  simp only [scans, Formula.size, letter, head, state, size_unary]
  omega

/-- The size of `Φ^∃_{q,a}`. -/
theorem size_phiEx_le (hK : CmpBound (Aux M) N K)
    (q : M.State) (a : M.Letter) (t₁ t₂ : M.Transition) :
    (phiEx N q a t₁ t₂).size ≤ 62 + 8 * K := by
  have h := size_scans_le hK q a
  have h₁ := size_psi_le hK t₁
  have h₂ := size_psi_le hK t₂
  simp only [phiEx, Formula.size, size_imp, size_unary]
  omega

/-- The size of `Φ^∀_{q,a}`. -/
theorem size_phiAll_le (hK : CmpBound (Aux M) N K)
    (q : M.State) (a : M.Letter) (t₁ t₂ : M.Transition) :
    (phiAll N q a t₁ t₂).size ≤ 68 + 8 * K := by
  have h := size_scans_le hK q a
  have h₁ := size_psi_le hK t₁
  have h₂ := size_psi_le hK t₂
  simp only [phiAll, Formula.size, size_imp, size_unary]
  omega

/-- The size of a conjunction over all pairs of a state of a given kind and a letter. -/
theorem size_transitions_le (M : ATM) (k : StateKind)
    (F : M.State → M.Letter → Fm (Aux M)) (b : ℕ) (h : ∀ q a, (F q a).size ≤ b) :
    (Formula.bigAnd ((statesOf M k).flatMap fun q =>
      (List.finRange M.numLetters).map fun a => F q a)).size ≤
      1 + M.numStates * M.numLetters * (b + 1) := by
  have h₁ := size_bigAnd_le ((statesOf M k).flatMap fun q =>
      (List.finRange M.numLetters).map fun a => F q a) b (by
      intro φ hφ
      obtain ⟨q, -, hφ⟩ := List.mem_flatMap.1 hφ
      obtain ⟨a, -, rfl⟩ := List.mem_map.1 hφ
      exact h q a)
  have h₂ := length_flatMap_le (fun q =>
      (List.finRange M.numLetters).map fun a => F q a) (statesOf M k) M.numLetters (by
      intro q _
      simp)
  have h₃ := length_statesOf_le M k
  have h₄ : (statesOf M k).length * M.numLetters ≤ M.numStates * M.numLetters :=
    Nat.mul_le_mul_right _ h₃
  have h₅ := Nat.mul_le_mul_right (b + 1) (h₂.trans h₄)
  omega

/-- The size of `φ_{M,u}` in terms of a bound on the sizes of the comparisons. -/
theorem size_phiRun_le (hK : CmpBound (Aux M) N K)
    (t₁ t₂ : M.State → M.Letter → M.Transition) (rej : M.State) (u : List M.Letter) :
    (phiRun M t₁ t₂ rej u N).size ≤
      91 + 9 * K + 19 * M.numLetters + 4 * (M.numLetters * M.numLetters) + 6 * M.numStates +
        7 * (M.numStates * M.numStates) + 8 * u.length + 2 * (u.length * K) +
        132 * (M.numStates * M.numLetters) + 16 * (M.numStates * M.numLetters * K) := by
  have h₁ := size_phi1_le M
  have h₂ := size_phi2_le hK
  have h₃ := size_phi3_le M
  have h₄ := size_phi4_le hK
  have h₅ := size_phi5_le hK u
  have h₆ := size_phi6_le hK u
  have h₇ := size_phi7_le hK
  have h₈ := size_phi8 M rej
  have hE := size_transitions_le M .existential
    (fun q a => phiEx N q a (t₁ q a) (t₂ q a)) (62 + 8 * K)
    fun q a => size_phiEx_le hK q a _ _
  have hA := size_transitions_le M .universal
    (fun q a => phiAll N q a (t₁ q a) (t₂ q a)) (68 + 8 * K)
    fun q a => size_phiAll_le hK q a _ _
  simp only [phiRun, Formula.size, Formula.bigAnd]
  nlinarith

end sizes

/-! ### Templates filled with binary numbers -/

/-- A template with its placeholders `none` replaced by the word `ds`. -/
def fill {Δ : Type} (ds : List Δ) (t : List (Option Δ)) : List Δ :=
  t.flatMap fun x => x.elim ds fun d => [d]

/-- The empty template. -/
@[simp] theorem fill_nil {Δ : Type} (ds : List Δ) : fill ds [] = [] := rfl

/-- A template that starts with a letter. -/
@[simp] theorem fill_cons_some {Δ : Type} (ds : List Δ) (d : Δ) (t : List (Option Δ)) :
    fill ds (some d :: t) = d :: fill ds t := rfl

/-- A template that starts with a placeholder. -/
@[simp] theorem fill_cons_none {Δ : Type} (ds : List Δ) (t : List (Option Δ)) :
    fill ds (none :: t) = ds ++ fill ds t := rfl

/-- Filling the concatenation of two templates. -/
@[simp] theorem fill_append {Δ : Type} (ds : List Δ) (s t : List (Option Δ)) :
    fill ds (s ++ t) = fill ds s ++ fill ds t := by
  simp [fill]

/-- A template without placeholders is filled by itself. -/
@[simp] theorem fill_map_some {Δ : Type} (ds : List Δ) (l : List Δ) :
    fill ds (l.map some) = l := by
  induction l with
  | nil => rfl
  | cons d l ih => simp [ih]

/-- One filled template for every letter of a word: the placeholders of the template of the
`j`-th letter are replaced by the binary digits of `i + j`, least significant first. -/
def numbered {Θ Δ : Type} (tpl : Θ → List (Option Δ)) (dig : Bool → Δ) : ℕ → List Θ → List Δ
  | _, [] => []
  | i, a :: l => fill ((Nat.bits i).map dig) (tpl a) ++ numbered tpl dig (i + 1) l

/-- The filled templates of a concatenation of two words. -/
theorem numbered_append {Θ Δ : Type} (tpl : Θ → List (Option Δ)) (dig : Bool → Δ) (i : ℕ)
    (l₁ l₂ : List Θ) :
    numbered tpl dig i (l₁ ++ l₂) =
      numbered tpl dig i l₁ ++ numbered tpl dig (i + l₁.length) l₂ := by
  induction l₁ generalizing i with
  | nil => simp [numbered]
  | cons a l ih =>
      simp only [List.cons_append, numbered, ih, List.length_cons, List.append_assoc]
      rw [Nat.add_assoc, Nat.add_comm 1]

/-- The filled templates of the word `f j, f (j + 1), …, f (j + n - 1)`. -/
theorem numbered_map_range' {Θ Δ : Type} (tpl : Θ → List (Option Δ)) (dig : Bool → Δ)
    (f : ℕ → Θ) (j n : ℕ) :
    numbered tpl dig j ((List.range' j n).map f) =
      (List.range' j n).flatMap fun i => fill ((Nat.bits i).map dig) (tpl (f i)) := by
  induction n generalizing j with
  | zero => simp [numbered]
  | succ n ih => simp [List.range'_succ, numbered, ih]

/-- The filled templates of the word `f 0, f 1, …, f (n - 1)`. -/
theorem numbered_map_range {Θ Δ : Type} (tpl : Θ → List (Option Δ)) (dig : Bool → Δ)
    (f : ℕ → Θ) (n : ℕ) :
    numbered tpl dig 0 ((List.range n).map f) =
      (List.range n).flatMap fun i => fill ((Nat.bits i).map dig) (tpl (f i)) := by
  rw [List.range_eq_range', numbered_map_range']

/-- A number has at most as many binary digits as its value. -/
theorem length_bits_le (n : ℕ) : (Nat.bits n).length ≤ n := by
  rw [Nat.size_eq_bits_len]
  exact Nat.size_le.2 Nat.lt_two_pow_self

/-- Reading a word with a binary counter as the state writes its filled templates. -/
theorem mapAccum_numbered {Θ Δ : Type} (tpl : Θ → List (Option Δ)) (dig : Bool → Δ)
    (l : List Θ) (i : ℕ) (o : List Δ) :
    mapAccum (fun _ s => binSucc s) (fun a s => fill (s.map dig) (tpl a)) l (Nat.bits i) o =
      (Nat.bits (i + l.length), o ++ numbered tpl dig i l) := by
  induction l generalizing i o with
  | nil => simp [numbered]
  | cons a l ih =>
      rw [MapAccum.mapAccum_cons, binSucc_bits, ih]
      simp only [numbered, List.length_cons, List.append_assoc]
      rw [Nat.add_assoc, Nat.add_comm 1]

/-- Filling a fixed template with the letter-to-letter image of a word is computable in
polynomial time. -/
theorem polyTime_fill {Δ : Type} [Fintype Δ] (dig : Bool → Δ) (t : List (Option Δ)) :
    PolyTime (fun s : List Bool => fill (s.map dig) t) := by
  induction t with
  | nil => exact polyTime_const []
  | cons x t ih =>
      cases x with
      | none => exact polyTime_of_eq (polyTime_append (polyTime_map dig) ih) fun s => rfl
      | some d => exact polyTime_of_eq (polyTime_cons d ih) fun s => rfl

/-- Filling one template for every letter of a word that is computable in polynomial time,
with the letters numbered in binary, is computable in polynomial time. -/
theorem polyTime_numbered {Γ Θ Δ : Type} [Fintype Θ] [Fintype Δ] (tpl : Θ → List (Option Δ))
    (dig : Bool → Δ) {ctr : List Γ → List Θ} (hctr : PolyTime ctr) :
    PolyTime (fun w => numbered tpl dig 0 (ctr w)) := by
  have := finite_of_polyTime hctr
  have := Fintype.ofFinite Γ
  obtain ⟨pc, hpc⟩ := polyTime_length_le hctr
  refine polyTime_of_eq (polyTime_mapAccum (update := fun _ s => binSucc s)
    (fun _ => polyTime_binSucc) (emit := fun a s => fill (s.map dig) (tpl a))
    (fun a => polyTime_fill dig (tpl a)) hctr (init := fun _ => []) (polyTime_const [])
    (q := pc) fun w k _ => ?_) fun w => ?_
  · have h := mapAccum_numbered tpl dig ((ctr w).take k) 0 []
    rw [Nat.zero_bits] at h
    rw [← MapAccum.mapAccum_fst (emit := fun a s => fill (s.map dig) (tpl a)) (o := []), h]
    refine (length_bits_le _).trans ?_
    rw [Nat.zero_add, List.length_take]
    exact (Nat.min_le_right _ _).trans (hpc w)
  · have h := mapAccum_numbered tpl dig (ctr w) 0 []
    rw [Nat.zero_bits] at h
    rw [h]
    rfl

/-! ### Two nested loops -/

/-- A word with one marked position: the letters before it carry `some false`, the letter at
it `none`, the letters after it `some true`. -/
def marked {Θ : Type} (pre : List Θ) (a : Θ) (post : List Θ) : List (Θ × Option Bool) :=
  pre.map (fun x => (x, some false)) ++ (a, none) :: post.map fun x => (x, some true)

/-- The transducer moving the mark of a marked word one position to the right. -/
def advanceFrom {Θ : Type} : Bool → List (Θ × Option Bool) → List (Θ × Option Bool) :=
  transduce (σ := Bool) (fun _ x => x.2.isNone)
    (fun b x => [(x.1, if b then none else some (x.2.getD false))]) fun _ => []

/-- Moving the mark keeps the length. -/
theorem length_advanceFrom {Θ : Type} (b : Bool) (s : List (Θ × Option Bool)) :
    (advanceFrom b s).length = s.length := by
  induction s generalizing b with
  | nil => rfl
  | cons x s ih =>
      unfold advanceFrom at ih ⊢
      rw [transduce_cons, List.length_append, ih]
      simp [Nat.add_comm]

/-- Moving the mark changes nothing after the mark. -/
theorem advanceFrom_after {Θ : Type} (post : List Θ) :
    advanceFrom false (post.map fun x => (x, some true)) = post.map fun x => (x, some true) := by
  induction post with
  | nil => rfl
  | cons x post ih =>
      unfold advanceFrom at ih ⊢
      rw [List.map_cons, transduce_cons]
      simp only [Option.isNone_some, Bool.false_eq_true, if_false, Option.getD_some]
      rw [ih]
      rfl

/-- Moving the mark of a word marked at a position marks it at the next position. -/
theorem advanceFrom_marked {Θ : Type} (pre : List Θ) (a b : Θ) (post : List Θ) :
    advanceFrom false (marked pre a (b :: post)) = marked (pre ++ [a]) b post := by
  induction pre with
  | nil =>
      have h := advanceFrom_after post
      unfold advanceFrom at h ⊢
      simp only [marked, List.map_nil, List.nil_append, List.map_cons, transduce_cons,
        Option.isNone_none, Option.isNone_some, Bool.false_eq_true, if_false, if_true,
        Option.getD_none, h]
      rfl
  | cons x pre ih =>
      unfold advanceFrom at ih ⊢
      simp only [marked, List.map_cons, List.cons_append, transduce_cons, Option.isNone_some,
        Bool.false_eq_true, if_false, Option.getD_some] at ih ⊢
      rw [ih]
      rfl

/-- The transducer marking the first position of a word. -/
def markFirst {Θ : Type} : List Θ → List (Θ × Option Bool) :=
  transduce (σ := Bool) (fun _ _ => true) (fun b x => [(x, if b then some true else none)])
    (fun _ => []) false

/-- Marking the first position of a nonempty word. -/
theorem markFirst_cons {Θ : Type} (a : Θ) (post : List Θ) :
    markFirst (a :: post) = marked [] a post := by
  unfold markFirst
  rw [transduce_cons, transduce_of_absorbing _ _ _ true (fun _ => rfl)]
  have h : ∀ l : List Θ, l.flatMap (fun x => [(x, some true)]) = l.map fun x => (x, some true) := by
    intro l
    induction l with
    | nil => rfl
    | cons x l ih => simp [ih]
  simp [marked, h]

/-- Marking the first position keeps the length. -/
theorem length_markFirst {Θ : Type} (l : List Θ) : (markFirst l).length = l.length := by
  cases l with
  | nil => rfl
  | cons a post => simp [markFirst_cons, marked]

/-- A template with its slots `Sum.inr k` replaced by the words `val k`. -/
def fillSlots {Δ κ : Type} (val : κ → List Δ) (t : List (Δ ⊕ κ)) : List Δ :=
  t.flatMap fun x => x.elim (fun d => [d]) val

/-- The empty template. -/
@[simp] theorem fillSlots_nil {Δ κ : Type} (val : κ → List Δ) : fillSlots val [] = [] := rfl

/-- A template that starts with a letter. -/
@[simp] theorem fillSlots_cons_inl {Δ κ : Type} (val : κ → List Δ) (d : Δ) (t : List (Δ ⊕ κ)) :
    fillSlots val (Sum.inl d :: t) = d :: fillSlots val t := rfl

/-- A template that starts with a slot. -/
@[simp] theorem fillSlots_cons_inr {Δ κ : Type} (val : κ → List Δ) (k : κ) (t : List (Δ ⊕ κ)) :
    fillSlots val (Sum.inr k :: t) = val k ++ fillSlots val t := rfl

/-- Two nested loops over a word: for every position, the template `outer` of its letter is
written, with every slot `k` replaced by one filled template `slot k` for every letter of the
word marked at that position. -/
def nested {Θ Δ κ : Type} (outer : Θ → List (Δ ⊕ κ))
    (slot : κ → Θ × Option Bool → List (Option Δ)) (dig : Bool → Δ) : List Θ → List Θ → List Δ
  | _, [] => []
  | pre, a :: post =>
      fillSlots (fun k => numbered (slot k) dig 0 (marked pre a post)) (outer a) ++
        nested outer slot dig (pre ++ [a]) post

/-- Reading a word with its marked copy as the state writes the two nested loops. -/
theorem mapAccum_nested {Θ Δ κ : Type} (outer : Θ → List (Δ ⊕ κ))
    (slot : κ → Θ × Option Bool → List (Option Δ)) (dig : Bool → Δ) (post pre : List Θ) (a : Θ)
    (o : List Δ) :
    (mapAccum (fun _ s => advanceFrom false s)
      (fun a s => fillSlots (fun k => numbered (slot k) dig 0 s) (outer a)) (a :: post)
      (marked pre a post) o).2 = o ++ nested outer slot dig pre (a :: post) := by
  induction post generalizing pre a o with
  | nil => simp [nested]
  | cons b post ih =>
      rw [MapAccum.mapAccum_cons, advanceFrom_marked, ih]
      simp [nested]

/-- Moving the mark several times keeps the length. -/
theorem length_foldl_advance {Θ Θ' : Type} (l : List Θ') (s : List (Θ × Option Bool)) :
    (l.foldl (fun s _ => advanceFrom false s) s).length = s.length := by
  induction l generalizing s with
  | nil => rfl
  | cons a l ih => rw [List.foldl_cons, ih, length_advanceFrom]

/-- Filling the slots of a fixed template with the filled templates of a marked word is
computable in polynomial time. -/
theorem polyTime_fillSlots {Θ Δ κ : Type} [Fintype Θ] [Fintype Δ]
    (slot : κ → Θ × Option Bool → List (Option Δ)) (dig : Bool → Δ) (t : List (Δ ⊕ κ)) :
    PolyTime (fun s : List (Θ × Option Bool) =>
      fillSlots (fun k => numbered (slot k) dig 0 s) t) := by
  induction t with
  | nil => exact polyTime_const []
  | cons x t ih =>
      cases x with
      | inl d => exact polyTime_of_eq (polyTime_cons d ih) fun s => rfl
      | inr k =>
          exact polyTime_of_eq (polyTime_append (polyTime_numbered (slot k) dig polyTime_id) ih)
            fun s => rfl

/-- Two nested loops over a word computable in polynomial time are computable in polynomial
time. -/
theorem polyTime_nested {Γ Θ Δ κ : Type} [Fintype Θ] [Fintype Δ] (outer : Θ → List (Δ ⊕ κ))
    (slot : κ → Θ × Option Bool → List (Option Δ)) (dig : Bool → Δ) {ctr : List Γ → List Θ}
    (hctr : PolyTime ctr) : PolyTime (fun w => nested outer slot dig [] (ctr w)) := by
  have := finite_of_polyTime hctr
  have := Fintype.ofFinite Γ
  obtain ⟨pc, hpc⟩ := polyTime_length_le hctr
  have hadv : PolyTime (advanceFrom false : List (Θ × Option Bool) → _) :=
    polyTime_transduce _ _ _ _
  have hfirst : PolyTime (markFirst : List Θ → _) := polyTime_transduce _ _ _ _
  refine polyTime_of_eq (polyTime_mapAccum (update := fun _ s => advanceFrom false s)
    (fun _ => hadv)
    (emit := fun a s => fillSlots (fun k => numbered (slot k) dig 0 s) (outer a))
    (fun a => polyTime_fillSlots slot dig (outer a)) hctr (init := fun w => markFirst (ctr w))
    (polyTime_comp hctr hfirst) (q := pc) fun w k _ => ?_) fun w => ?_
  · rw [length_foldl_advance, length_markFirst]
    exact hpc w
  · cases h : ctr w with
    | nil => rfl
    | cons a post =>
        rw [markFirst_cons, mapAccum_nested]
        rfl

/-! ### The loops over a range of numbers -/

/-- A concatenation of empty words is empty. -/
theorem flatMap_nil_fun {β γ : Type} (l : List β) : (l.flatMap fun _ => ([] : List γ)) = [] := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, ih, List.append_nil]

/-- A concatenation over the letters that pass a test is a concatenation over all letters,
with the empty word for those that fail. -/
theorem flatMap_filter_eq {β γ : Type} (p : β → Bool) (g : β → List γ) (l : List β) :
    (l.filter p).flatMap g = l.flatMap fun a => if p a then g a else [] := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      rw [List.filter_cons, List.flatMap_cons, ← ih]
      by_cases h : p a <;> simp [h]

/-- The numbers below `N` that are greater than `i` are `i + 1, …, N - 1`. -/
theorem filter_lt_range (N i : ℕ) :
    ((List.range N).filter fun j => i < j) = List.range' (i + 1) (N - (i + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [List.range_succ, List.filter_append, ih]
      by_cases h : i < N
      · have h' : N + 1 - (i + 1) = (N - (i + 1)) + 1 := by omega
        rw [h', List.range'_concat]
        simp [h]
      · have h₁ : N - (i + 1) = 0 := by omega
        have h₂ : N + 1 - (i + 1) = 0 := by omega
        simp [h, h₁, h₂]

/-- The filled templates of the word `f 0, …, f (i + m)` marked at the position `i`. -/
theorem numbered_marked_range {Θ Δ : Type} (tpl : Θ × Option Bool → List (Option Δ))
    (dig : Bool → Δ) (f : ℕ → Θ) (i m : ℕ) :
    numbered tpl dig 0 (marked ((List.range i).map f) (f i) ((List.range' (i + 1) m).map f)) =
      ((List.range i).flatMap fun j => fill ((Nat.bits j).map dig) (tpl (f j, some false))) ++
        (fill ((Nat.bits i).map dig) (tpl (f i, none)) ++
          (List.range' (i + 1) m).flatMap fun j =>
            fill ((Nat.bits j).map dig) (tpl (f j, some true))) := by
  unfold marked
  simp only [numbered_append, List.map_map, Function.comp_def, List.length_map,
    List.length_range, Nat.zero_add, numbered]
  rw [numbered_map_range tpl dig (fun j => (f j, some false)) i,
    numbered_map_range' tpl dig (fun j => (f j, some true)) (i + 1) m]

/-- The two nested loops over the word `f i, …, f (N - 1)`, started after `f 0, …, f (i - 1)`. -/
theorem nested_range_aux {Θ Δ κ : Type} (outer : Θ → List (Δ ⊕ κ))
    (slot : κ → Θ × Option Bool → List (Option Δ)) (dig : Bool → Δ) (f : ℕ → Θ) (N : ℕ) :
    ∀ n i, i + n = N →
      nested outer slot dig ((List.range i).map f) ((List.range' i n).map f) =
        (List.range' i n).flatMap fun j =>
          fillSlots (fun k => numbered (slot k) dig 0
            (marked ((List.range j).map f) (f j) ((List.range' (j + 1) (N - (j + 1))).map f)))
            (outer (f j)) := by
  intro n
  induction n with
  | zero =>
      intro i _
      simp [nested]
  | succ n ih =>
      intro i hi
      have hN : N - (i + 1) = n := by omega
      have hpre : (List.range i).map f ++ [f i] = (List.range (i + 1)).map f := by
        rw [List.range_succ, List.map_append]
        rfl
      rw [List.range'_succ, List.map_cons, nested, List.flatMap_cons, hN, hpre,
        ih (i + 1) (by omega)]

/-- The two nested loops over the word `f 0, …, f (N - 1)`. -/
theorem nested_range {Θ Δ κ : Type} (outer : Θ → List (Δ ⊕ κ))
    (slot : κ → Θ × Option Bool → List (Option Δ)) (dig : Bool → Δ) (f : ℕ → Θ) (N : ℕ) :
    nested outer slot dig [] ((List.range N).map f) =
      (List.range N).flatMap fun j =>
        fillSlots (fun k => numbered (slot k) dig 0
          (marked ((List.range j).map f) (f j) ((List.range' (j + 1) (N - (j + 1))).map f)))
          (outer (f j)) := by
  have h := nested_range_aux outer slot dig f N N 0 (by omega)
  rw [List.range_eq_range']
  exact h

/-! ### The tokens of the formulas -/

variable {M : ATM}

/-- The tokens of a formula over `σ_enc` and `σ_aux`, with the names numbered by `enc`. -/
def tk (φ : Fm (Aux M)) : List Token := tokens (number (enc M) Empty.elim φ)

/-- The tokens of a term. -/
def tt (t : Term Empty) : List Token := termTokens (numberTerm Empty.elim t)

/-- The tokens of a negation. -/
theorem tk_neg (φ : Fm (Aux M)) : tk (Formula.neg φ) = Token.neg :: tk φ := rfl

/-- The tokens of a conjunction. -/
theorem tk_and (φ ψ : Fm (Aux M)) : tk (Formula.and φ ψ) = Token.and :: (tk φ ++ tk ψ) := rfl

/-- The tokens of a disjunction. -/
theorem tk_or (φ ψ : Fm (Aux M)) : tk (Formula.or φ ψ) = Token.or :: (tk φ ++ tk ψ) := rfl

/-- The tokens of a universal quantification. -/
theorem tk_all (v : Var) (φ : Fm (Aux M)) :
    tk (Formula.all v φ) = Token.all :: varToken v :: tk φ := rfl

/-- The tokens of an implication. -/
theorem tk_imp (φ ψ : Fm (Aux M)) :
    tk (Formula.imp φ ψ) = Token.or :: Token.neg :: (tk φ ++ tk ψ) := rfl

/-- The tokens of an equivalence. -/
theorem tk_iff (φ ψ : Fm (Aux M)) :
    tk (Formula.iff φ ψ) = Token.and :: (Token.or :: Token.neg :: (tk φ ++ tk ψ) ++
      Token.or :: Token.neg :: (tk ψ ++ tk φ)) := rfl

/-- The tokens of a conjunction of a list of formulas. -/
theorem tk_bigAnd (l : List (Fm (Aux M))) :
    tk (Formula.bigAnd l) = (l.flatMap fun φ => Token.and :: tk φ) ++ [Token.verum] := by
  induction l with
  | nil => rfl
  | cons φ l ih =>
      rw [Formula.bigAnd, tk_and, ih]
      simp

/-- The tokens of a disjunction of a list of formulas. -/
theorem tk_bigOr (l : List (Fm (Aux M))) :
    tk (Formula.bigOr l) =
      (l.flatMap fun φ => Token.or :: tk φ) ++ [Token.neg, Token.verum] := by
  induction l with
  | nil => rfl
  | cons φ l ih =>
      rw [Formula.bigOr, tk_or, ih]
      simp

/-- The tokens of a unary atom. -/
theorem tk_unary (P : Name (Aux M)) (t : Term Empty) :
    tk (unary P t) = Token.rel :: (numTokens (enc M P) ++ (tt t ++ [Token.stop])) := by
  simp [tk, tt, unary, Formula.rel, number, numberAtom, tokens, atomTokens]

/-- The tokens of the number `4i + 3` of `Dᵢ`. -/
theorem numTokens_D (i : ℕ) :
    numTokens (4 * i + 3) =
      Token.one :: Token.one :: ((Nat.bits i).map digit ++ [Token.stop]) := by
  have h : 4 * i + 3 = 2 * (2 * i + 1) + 1 := by ring
  rw [numTokens, h, Nat.bit1_bits, Nat.bit1_bits]
  rfl

/-- The tokens of the number `8i + 5` of `Cᵢ`. -/
theorem numTokens_C (i : ℕ) :
    numTokens (8 * i + 5) =
      Token.one :: Token.zero :: Token.one :: ((Nat.bits i).map digit ++ [Token.stop]) := by
  have h : 8 * i + 5 = 2 * (2 * (2 * i + 1)) + 1 := by ring
  rw [numTokens, h, Nat.bit1_bits, Nat.bit0_bits _ (by omega), Nat.bit1_bits]
  rfl

/-- The template of the atoms `Bᵢ(t)` of a family of names whose numbers, in binary, are a
fixed word followed by the digits of `i`. -/
def atomT (pfx ts : List Token) : List (Option Token) :=
  some Token.rel :: (pfx.map some ++ none :: some Token.stop :: (ts.map some ++ [some Token.stop]))

/-- The template of an atom filled with digits. -/
theorem fill_atomT (ds pfx ts : List Token) :
    fill ds (atomT pfx ts) = Token.rel :: (pfx ++ (ds ++ Token.stop :: (ts ++ [Token.stop]))) := by
  simp [atomT]

/-- The atoms `Bᵢ(t)` of the family `B` are written by the template with the word `pfx`. -/
def BitFamily (M : ATM) (B : ℕ → Name (Aux M)) (pfx : List Token) : Prop :=
  ∀ (i : ℕ) (t : Term Empty), tk (unary (B i) t) = fill ((Nat.bits i).map digit) (atomT pfx (tt t))

/-- The atoms `Dᵢ(t)` are written by the template with the word `11`. -/
theorem bitFamily_D (M : ATM) : BitFamily M Name.D [Token.one, Token.one] := by
  intro i t
  rw [tk_unary, fill_atomT]
  show Token.rel :: (numTokens (4 * i + 3) ++ _) = _
  rw [numTokens_D]
  simp

/-- The atoms `Cᵢ(t)` are written by the template with the word `101`. -/
theorem bitFamily_C (M : ATM) : BitFamily M Name.C [Token.one, Token.zero, Token.one] := by
  intro i t
  rw [tk_unary, fill_atomT]
  show Token.rel :: (numTokens (8 * i + 5) ++ _) = _
  rw [numTokens_C]
  simp

/-- The template of the literals `Bᵢ(t)` and `¬Bᵢ(t)`. -/
def litT (pfx ts : List Token) (b : Bool) : List (Option Token) :=
  if b then atomT pfx ts else some Token.neg :: atomT pfx ts

/-- The template of an equivalence of two templates. -/
def iffT (a b : List (Option Token)) : List (Option Token) :=
  some Token.and :: some Token.or :: some Token.neg ::
    (a ++ (b ++ some Token.or :: some Token.neg :: (b ++ a)))

variable {B : ℕ → Name (Aux M)} {pfx : List Token}

/-- The tokens of a literal `Bᵢ(t)` or `¬Bᵢ(t)`. -/
theorem tk_bitLit (hB : BitFamily M B pfx) (i : ℕ) (b : Bool) (t : Term Empty) :
    tk (bitLit B i b t) = fill ((Nat.bits i).map digit) (litT pfx (tt t) b) := by
  cases b
  · simp [bitLit, litT, tk_neg, hB i t]
  · simp [bitLit, litT, hB i t]

/-- The `N` bits of a number, most significant first. -/
def bitword (N ℓ : ℕ) : List Bool := (List.range N).map fun i => msbBit N i ℓ

/-- The tokens of `B(t) = ℓ`: one filled template for every bit of `ℓ`. -/
theorem tk_valEq (hB : BitFamily M B pfx) (N ℓ : ℕ) (t : Term Empty) :
    tk (valEq N B ℓ t) =
      numbered (fun b => some Token.and :: litT pfx (tt t) b) digit 0 (bitword N ℓ) ++
        [Token.verum] := by
  rw [valEq, tk_bigAnd, List.flatMap_map, bitword, numbered_map_range]
  simp only [fill_cons_some, tk_bitLit hB]

/-- A word of `N` equal letters as the image of `0, …, N - 1`. -/
theorem replicate_unit (N : ℕ) : List.replicate N () = (List.range N).map fun _ => () := by
  simp

/-- The tokens of `B(s) = B(t)`: one filled template for every `i < N`. -/
theorem tk_valSame (hB : BitFamily M B pfx) (N : ℕ) (s t : Term Empty) :
    tk (valSame N B s t) =
      numbered (fun _ : Unit => some Token.and :: iffT (atomT pfx (tt s)) (atomT pfx (tt t))) digit
        0 (List.replicate N ()) ++ [Token.verum] := by
  rw [valSame, tk_bigAnd, List.flatMap_map, replicate_unit, numbered_map_range]
  simp only [fill_cons_some, fill_append, iffT, tk_iff, hB _ _, List.append_assoc,
    List.cons_append]

/-- The outer template of `B(t) = B(s) + 1`: one disjunct. -/
def succOuter : Unit → List (Token ⊕ ℕ) := fun _ =>
  [.inl .or, .inl .and, .inl .and, .inl .and, .inl .neg, .inr 0, .inr 1, .inr 2, .inl .verum,
    .inr 3, .inl .verum]

/-- The inner templates of `B(t) = B(s) + 1`. -/
def succSlot (pfx ts ts' : List Token) (k : ℕ) (x : Unit × Option Bool) : List (Option Token) :=
  if k = 0 then (if x.2 = none then atomT pfx ts else [])
  else if k = 1 then (if x.2 = none then atomT pfx ts' else [])
  else if k = 2 then
    (if x.2 = some true then
      some Token.and :: some Token.and :: (atomT pfx ts ++ some Token.neg :: atomT pfx ts')
    else [])
  else (if x.2 = some false then some Token.and :: iffT (atomT pfx ts) (atomT pfx ts') else [])

/-- The tokens of `B(t) = B(s) + 1`: two nested loops over `0, …, N - 1`. -/
theorem tk_valSucc (hB : BitFamily M B pfx) (N : ℕ) (s t : Term Empty) :
    tk (valSucc N B s t) =
      nested succOuter (succSlot pfx (tt s) (tt t)) digit [] (List.replicate N ()) ++
        [Token.neg, Token.verum] := by
  rw [valSucc, tk_bigOr, List.flatMap_map, replicate_unit, nested_range]
  congr 1
  refine List.flatMap_congr fun i _ => ?_
  simp only [succOuter, fillSlots_cons_inl, fillSlots_cons_inr, fillSlots_nil,
    numbered_marked_range, succSlot, fill_nil, flatMap_nil_fun, fill_cons_some, fill_append,
    iffT, tk_and, tk_neg, tk_bigAnd, tk_iff, List.flatMap_map, filter_lt_range, hB _ _,
    List.append_assoc, List.cons_append, List.nil_append, List.append_nil, if_true, if_false,
    reduceCtorEq, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, Nat.reduceEqDiff, one_ne_zero,
    Option.some.injEq, Bool.true_eq_false, Bool.false_eq_true]

/-- The outer template of `B(t) ≥ ℓ`: one disjunct for every bit `0` of `ℓ`. -/
def geOuter (b : Bool) : List (Token ⊕ ℕ) :=
  if b then [] else [.inl .or, .inl .and, .inr 0, .inr 1, .inl .verum]

/-- The inner templates of `B(t) ≥ ℓ`. -/
def geSlot (pfx ts : List Token) (k : ℕ) (x : Bool × Option Bool) : List (Option Token) :=
  if k = 0 then (if x.2 = none then atomT pfx ts else [])
  else (if x.2 = some false then some Token.and :: litT pfx ts x.1 else [])

/-- The tokens of `B(t) ≥ ℓ`: those of `B(t) = ℓ`, and two nested loops over the bits of `ℓ`. -/
theorem tk_valGe (hB : BitFamily M B pfx) (N ℓ : ℕ) (t : Term Empty) :
    tk (valGe N B ℓ t) =
      Token.or :: (tk (valEq N B ℓ t) ++
        (nested geOuter (geSlot pfx (tt t)) digit [] (bitword N ℓ) ++
          [Token.neg, Token.verum])) := by
  rw [valGe, tk_or, tk_bigOr, List.flatMap_map, flatMap_filter_eq, bitword, nested_range]
  congr 3
  refine List.flatMap_congr fun i _ => ?_
  simp only [numbered_marked_range]
  cases h : msbBit N i ℓ
  · simp only [geOuter, fillSlots_cons_inl, fillSlots_cons_inr, fillSlots_nil,
      geSlot, fill_nil, flatMap_nil_fun, fill_cons_some,
      tk_and, tk_bigAnd, List.flatMap_map, hB _ _, tk_bitLit hB,
      List.nil_append, List.append_nil, if_true, if_false,
      reduceCtorEq, one_ne_zero, Bool.not_false, Bool.false_eq_true, Option.some.injEq,
      Bool.true_eq_false]
  · simp [geOuter]

/-! ### The bits of a number -/

/-- The first `N` binary digits of a number, least significant first, padded with zeros. -/
theorem map_testBit_range (ℓ : ℕ) : ∀ N m : ℕ, N ≤ m →
    (List.range N).map ℓ.testBit = (Nat.bits ℓ ++ List.replicate m false).take N := by
  induction ℓ using Nat.binaryRec' with
  | zero =>
      intro N m h
      have h₀ : Nat.testBit 0 = fun _ => false := funext Nat.zero_testBit
      simp [h₀, List.take_replicate, Nat.min_eq_left h]
  | bit b n hn ih =>
      intro N m h
      cases N with
      | zero => simp
      | succ N =>
          rw [Nat.bits_append_bit n b hn, List.range_succ_eq_map, List.map_cons, List.map_map,
            List.cons_append, List.take_succ_cons, Nat.testBit_bit_zero, ← ih N m (by omega)]
          congr 1
          refine List.map_congr_left fun j _ => ?_
          simp [Nat.testBit_bit_succ]

/-- The `N` bits of a number, most significant first: its binary digits, padded with zeros to
the length `N`, cut at `N`, and reversed. -/
theorem bitword_eq (N ℓ : ℕ) :
    bitword N ℓ = ((Nat.bits ℓ ++ List.replicate N false).take N).reverse := by
  have h : (List.range N).reverse = (List.range N).map fun i => N - 1 - i := by
    conv_lhs => rw [List.range_eq_range']
    rw [List.reverse_range']
    simp
  rw [← map_testBit_range ℓ N N le_rfl, ← List.map_reverse, h, List.map_map]
  rfl

/-- The bits of `0`. -/
theorem bitword_zero (N : ℕ) : bitword N 0 = List.replicate N false := by
  simp [bitword, msbBit]

/-- The bits of `2 ^ N - 1`. -/
theorem bitword_ones (N : ℕ) : bitword N (2 ^ N - 1) = List.replicate N true := by
  have h : ∀ i ∈ List.range N, msbBit N i (2 ^ N - 1) = true := by
    intro i hi
    have hi' := List.mem_range.1 hi
    simp only [msbBit, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
    omega
  rw [bitword, List.map_congr_left h]
  simp

/-! ### Formulas whose tokens are computable in polynomial time -/

/-- The tokens of a formula built from the input are computable in polynomial time. -/
def PT (M : ATM) (F : List M.Letter → Fm (Aux M)) : Prop := PolyTime (fun u => tk (F u))

variable {F G : List M.Letter → Fm (Aux M)}

/-- A fixed formula. -/
theorem PT.const (φ : Fm (Aux M)) : PT M (fun _ => φ) := polyTime_const _

/-- Conjunctions. -/
theorem PT.and (hF : PT M F) (hG : PT M G) : PT M (fun u => Formula.and (F u) (G u)) := by
  exact polyTime_cons Token.and (polyTime_append hF hG)

/-- Disjunctions. -/
theorem PT.or (hF : PT M F) (hG : PT M G) : PT M (fun u => Formula.or (F u) (G u)) := by
  exact polyTime_cons Token.or (polyTime_append hF hG)

/-- Negations. -/
theorem PT.neg (hF : PT M F) : PT M (fun u => Formula.neg (F u)) := by
  exact polyTime_cons Token.neg hF

/-- Universal quantifications. -/
theorem PT.all (hF : PT M F) (v : Var) : PT M (fun u => Formula.all v (F u)) := by
  exact polyTime_cons Token.all (polyTime_cons (varToken v) hF)

/-- Implications. -/
theorem PT.imp (hF : PT M F) (hG : PT M G) : PT M (fun u => Formula.imp (F u) (G u)) :=
  hF.neg.or hG

/-- Conjunctions over a fixed list. -/
theorem PT.bigAnd_map {ι : Type} (l : List ι) (H : ι → List M.Letter → Fm (Aux M))
    (h : ∀ i, PT M (H i)) : PT M (fun u => Formula.bigAnd (l.map fun i => H i u)) := by
  induction l with
  | nil => exact PT.const Formula.verum
  | cons i l ih => exact (h i).and ih

/-- Conjunctions over all pairs of members of two fixed lists. -/
theorem PT.bigAnd_flatMap {ι ι' : Type} (l : List ι) (l' : List ι')
    (H : ι → ι' → List M.Letter → Fm (Aux M)) (h : ∀ i j, PT M (H i j)) :
    PT M (fun u => Formula.bigAnd (l.flatMap fun i => l'.map fun j => H i j u)) := by
  have hl : ∀ u, (l.flatMap fun i => l'.map fun j => H i j u) =
      (l.flatMap fun i => l'.map fun j => (i, j)).map fun x => H x.1 x.2 u := by
    intro u
    rw [List.map_flatMap]
    refine List.flatMap_congr fun i _ => ?_
    rw [List.map_map]
    rfl
  have h' := PT.bigAnd_map (l.flatMap fun i => l'.map fun j => (i, j))
    (fun (x : ι × ι') u => H x.1 x.2 u) fun x => h x.1 x.2
  exact polyTime_of_eq h' fun u => by
    show tk (Formula.bigAnd ((l.flatMap fun i => l'.map fun j => (i, j)).map
      fun x => H x.1 x.2 u)) = tk (Formula.bigAnd (l.flatMap fun i => l'.map fun j => H i j u))
    rw [hl u]

section comparisons

variable (p : Polynomial ℕ)

/-- The bits of `0`, for `N = p(n)`. -/
theorem polyTime_bitword_zero :
    PolyTime (fun u : List M.Letter => bitword (p.eval u.length) 0) :=
  polyTime_of_eq (polyTime_replicate_eval p false) fun _ => (bitword_zero _).symm

/-- The bits of `2 ^ N - 1`, for `N = p(n)`. -/
theorem polyTime_bitword_ones :
    PolyTime (fun u : List M.Letter => bitword (p.eval u.length) (2 ^ p.eval u.length - 1)) :=
  polyTime_of_eq (polyTime_replicate_eval p true) fun _ => (bitword_ones _).symm

/-- The bits of the length `n` of the input, for `N = p(n)`. -/
theorem polyTime_bitword_length :
    PolyTime (fun u : List M.Letter => bitword (p.eval u.length) u.length) :=
  polyTime_of_eq (polyTime_comp (polyTime_padTo polyTime_bits_length p false) polyTime_reverse)
    fun _ => (bitword_eq _ _).symm

/-- The comparison `B(t) = ℓ`, for `N = p(n)` and a number `ℓ` whose bits are computable in
polynomial time. -/
theorem pt_valEq (hB : BitFamily M B pfx) (t : Term Empty) (ℓ : List M.Letter → ℕ)
    (hℓ : PolyTime (fun u : List M.Letter => bitword (p.eval u.length) (ℓ u))) :
    PT M (fun u => valEq (p.eval u.length) B (ℓ u) t) := by
  exact polyTime_of_eq (polyTime_append_const (polyTime_numbered _ digit hℓ) [Token.verum])
    fun u => (tk_valEq hB _ _ t).symm

/-- The comparison `B(s) = B(t)`, for `N = p(n)`. -/
theorem pt_valSame (hB : BitFamily M B pfx) (s t : Term Empty) :
    PT M (fun u => valSame (p.eval u.length) B s t) := by
  exact polyTime_of_eq (polyTime_append_const
    (polyTime_numbered _ digit (polyTime_replicate_eval p ())) [Token.verum])
    fun u => (tk_valSame hB _ s t).symm

/-- The comparison `B(t) = B(s) + 1`, for `N = p(n)`. -/
theorem pt_valSucc (hB : BitFamily M B pfx) (s t : Term Empty) :
    PT M (fun u => valSucc (p.eval u.length) B s t) := by
  exact polyTime_of_eq (polyTime_append_const
    (polyTime_nested succOuter (succSlot pfx (tt s) (tt t)) digit (polyTime_replicate_eval p ()))
    [Token.neg, Token.verum]) fun u => (tk_valSucc hB _ s t).symm

/-- The comparison `B(t) ≥ ℓ`, for `N = p(n)` and a number `ℓ` whose bits are computable in
polynomial time. -/
theorem pt_valGe (hB : BitFamily M B pfx) (t : Term Empty) (ℓ : List M.Letter → ℕ)
    (hℓ : PolyTime (fun u : List M.Letter => bitword (p.eval u.length) (ℓ u))) :
    PT M (fun u => valGe (p.eval u.length) B (ℓ u) t) := by
  exact polyTime_of_eq (polyTime_cons Token.or (polyTime_append (pt_valEq p hB t ℓ hℓ)
    (polyTime_append_const (polyTime_nested geOuter (geSlot pfx (tt t)) digit hℓ)
      [Token.neg, Token.verum]))) fun u => (tk_valGe hB _ _ t).symm

/-- The formula `Next(s, t)`, for `N = p(n)`. -/
theorem pt_next (s t : Term Empty) :
    PT M (fun u => (next (p.eval u.length) s t : Fm (Aux M))) :=
  ((PT.const (desc s t)).and (pt_valSame p (bitFamily_D M) s t)).and
    (pt_valSucc p (bitFamily_C M) s t)

/-- The formula `Down(s, t)`, for `N = p(n)`. -/
theorem pt_down (s t : Term Empty) :
    PT M (fun u => (down (p.eval u.length) s t : Fm (Aux M))) :=
  ((PT.const (desc s t)).and (pt_valSucc p (bitFamily_D M) s t)).and
    (pt_valSame p (bitFamily_C M) t s)

/-- The formula `ψ_t`, for `N = p(n)`. -/
theorem pt_psi (tr : M.Transition) : PT M (fun u => psi (p.eval u.length) tr) := by
  obtain ⟨q', a', d⟩ := tr
  cases d with
  | left =>
      exact ((PT.const (letter a' Term.y)).and
        (pt_valEq p (bitFamily_C M) Term.y (fun _ => 0) (polyTime_bitword_zero p)).neg).and
        (((pt_next p Term.x Term.y).imp
          (PT.const (Formula.and (head Term.x) (state q' Term.x)))).all Var.x)
  | right =>
      exact ((PT.const (letter a' Term.y)).and
        (pt_valEq p (bitFamily_C M) Term.y (fun u => 2 ^ p.eval u.length - 1)
          (polyTime_bitword_ones p)).neg).and
        (((pt_next p Term.y Term.x).imp
          (PT.const (Formula.and (head Term.x) (state q' Term.x)))).all Var.x)

/-- The formula `A_a(x) ∧ Q_q(x) ∧ H(x) ∧ Down(x, y)`, for `N = p(n)`. -/
theorem pt_scans (q : M.State) (a : M.Letter) : PT M (fun u => scans (p.eval u.length) q a) :=
  (PT.const (Formula.and (Formula.and (letter a Term.x) (state q Term.x)) (head Term.x))).and
    (pt_down p Term.x Term.y)

/-- The formula `Φ^∃_{q,a}`, for `N = p(n)`. -/
theorem pt_phiEx (q : M.State) (a : M.Letter) (t₁ t₂ : M.Transition) :
    PT M (fun u => phiEx (p.eval u.length) q a t₁ t₂) :=
  ((((pt_scans p q a).and (PT.const (unary Name.L Term.y))).imp
    ((pt_psi p t₁).or (pt_psi p t₂))).all Var.y).all Var.x

/-- The formula `Φ^∀_{q,a}`, for `N = p(n)`. -/
theorem pt_phiAll (q : M.State) (a : M.Letter) (t₁ t₂ : M.Transition) :
    PT M (fun u => phiAll (p.eval u.length) q a t₁ t₂) :=
  (((pt_scans p q a).imp
    (((PT.const (unary Name.L Term.y)).imp (pt_psi p t₁)).and
      ((PT.const (Formula.neg (unary Name.L Term.y))).imp (pt_psi p t₂)))).all Var.y).all Var.x

/-- The formula `Φ₂`, for `N = p(n)`. -/
theorem pt_phi2 : PT M (fun u => phi2 M (p.eval u.length)) :=
  ((((PT.const (desc Term.x Term.y)).and (pt_valSame p (bitFamily_D M) Term.x Term.y)).imp
    (PT.const (Formula.neg (Formula.and (head Term.x) (head Term.y))))).all Var.y).all Var.x

/-- The formula `Φ₄`, for `N = p(n)`. -/
theorem pt_phi4 : PT M (fun u => phi4 M (p.eval u.length)) :=
  (((pt_valEq p (bitFamily_D M) Term.x (fun _ => 0) (polyTime_bitword_zero p)).and
    (pt_valEq p (bitFamily_C M) Term.x (fun _ => 0) (polyTime_bitword_zero p))).imp
    (PT.const (Formula.and (head Term.x) (state M.init Term.x)))).all Var.x

/-- The formula `Φ₆`, for `N = p(n)`. -/
theorem pt_phi6 : PT M (fun u => phi6 M u (p.eval u.length)) :=
  (((pt_valEq p (bitFamily_D M) Term.x (fun _ => 0) (polyTime_bitword_zero p)).and
    (pt_valGe p (bitFamily_C M) Term.x (fun u => u.length) (polyTime_bitword_length p))).imp
    (PT.const (letter M.blank Term.x))).all Var.x

/-- The formula `Φ₇`, for `N = p(n)`. -/
theorem pt_phi7 : PT M (fun u => phi7 M (p.eval u.length)) :=
  ((((pt_down p Term.x Term.y).and (PT.const (Formula.neg (head Term.x)))).imp
    (PT.const (Formula.bigAnd ((List.finRange M.numLetters).map fun a =>
      Formula.iff (letter a Term.x) (letter a Term.y))))).all Var.y).all Var.x

end comparisons

/-! ### The conjunct `Φ₅` -/

/-- One word for every letter of a word, depending on the letter and on its position, counted
from `j`. -/
def withIdx {α β : Type} (H : ℕ → α → List β) : ℕ → List α → List β
  | _, [] => []
  | j, a :: l => H j a ++ withIdx H (j + 1) l

/-- A concatenation over the positions of a word, as a recursion on the word; positions are
counted from `j`. -/
theorem ofFn_flatMap_aux {α β γ : Type} (F : ℕ → α → β) (g : β → List γ) (l : List α) (j : ℕ) :
    (List.ofFn fun i : Fin l.length => F (j + i.val) (l.get i)).flatMap g =
      withIdx (fun j a => g (F j a)) j l := by
  induction l generalizing j with
  | nil => rfl
  | cons a l ih =>
      have h := ih (j + 1)
      simp only [Nat.add_assoc, Nat.add_comm 1] at h
      rw [withIdx, ← h]
      simp [List.ofFn_succ]

/-- A concatenation over the positions of a word, as a recursion on the word. -/
theorem ofFn_flatMap {α β γ : Type} (F : ℕ → α → β) (g : β → List γ) (l : List α) :
    (List.ofFn fun i : Fin l.length => F i.val (l.get i)).flatMap g =
      withIdx (fun j a => g (F j a)) 0 l := by
  have h := ofFn_flatMap_aux F g l 0
  simp only [Nat.zero_add] at h
  exact h

/-- The tokens of the conjunct of `Φ₅` for the letter `a` at the position `j`, with the token
of the conjunction in front. -/
def row5 (N j : ℕ) (a : M.Letter) : List Token :=
  Token.and :: tk (Formula.all Var.x (Formula.imp
    (Formula.and (valEq N Name.D 0 Term.x) (valEq N Name.C j Term.x)) (letter a Term.x)))

/-- The tokens of `Φ₅`: one conjunct for every letter of the input. -/
theorem tk_phi5 (u : List M.Letter) (N : ℕ) :
    tk (phi5 M u N) = withIdx (row5 N) 0 u ++ [Token.verum] := by
  rw [phi5, tk_bigAnd]
  congr 1
  exact ofFn_flatMap (fun j a => Formula.all Var.x (Formula.imp
    (Formula.and (valEq N Name.D 0 Term.x) (valEq N Name.C j Term.x)) (letter a Term.x)))
    (fun φ => Token.and :: tk φ) u

/-- The state of the loop for `Φ₅` at the position `i`: the binary digits of `i`, and `N` in
unary. -/
def st5 (N i : ℕ) : List (Bool ⊕ Unit) :=
  (Nat.bits i).map Sum.inl ++ (List.replicate N ()).map Sum.inr

/-- The step of the loop for `Φ₅` on its state. -/
def upd5 (s : List (Bool ⊕ Unit)) : List (Bool ⊕ Unit) :=
  (binSucc (lefts s)).map Sum.inl ++ (rights s).map Sum.inr

/-- The state of the loop for `Φ₅` holds the binary digits of the position. -/
theorem lefts_st5 (N i : ℕ) : lefts (st5 N i) = Nat.bits i := by
  simp only [st5, lefts_append, lefts_map_inl, lefts_map_inr, List.append_nil]

/-- The state of the loop for `Φ₅` holds `N` in unary. -/
theorem rights_st5 (N i : ℕ) : rights (st5 N i) = List.replicate N () := by
  simp only [st5, rights_append, rights_map_inl, rights_map_inr, List.nil_append]

/-- The step of the loop for `Φ₅` leads to the state of the next position. -/
theorem upd5_st5 (N i : ℕ) : upd5 (st5 N i) = st5 N (i + 1) := by
  rw [upd5, lefts_st5, rights_st5, binSucc_bits]
  rfl

/-- The template of one conjunct of `B(x) = ℓ`. -/
def eqT (pfx : List Token) (b : Bool) : List (Option Token) :=
  some Token.and :: litT pfx (tt Term.x) b

/-- The tokens written for the letter `a` in the state `s` of the loop for `Φ₅`. -/
def emit5 (a : M.Letter) (s : List (Bool ⊕ Unit)) : List Token :=
  Token.and :: Token.all :: Token.x :: Token.or :: Token.neg :: Token.and ::
    ((numbered (eqT [Token.one, Token.one]) digit 0 ((rights s).map fun _ => false) ++
        [Token.verum]) ++
      ((numbered (eqT [Token.one, Token.zero, Token.one]) digit 0
          ((lefts s ++ (rights s).map fun _ => false).take (rights s).length).reverse ++
        [Token.verum]) ++ tk (letter a Term.x : Fm (Aux M))))

/-- In the state of the position `j`, the loop for `Φ₅` writes the conjunct of the letter at
the position `j`. -/
theorem emit5_st5 (N j : ℕ) (a : M.Letter) : emit5 a (st5 N j) = row5 N j a := by
  rw [row5, tk_all, tk_imp, tk_and, tk_valEq (bitFamily_D M), bitword_zero,
    tk_valEq (bitFamily_C M), bitword_eq]
  simp only [emit5, lefts_st5, rights_st5, List.map_replicate, List.length_replicate, varToken,
    List.append_assoc, List.cons_append, List.nil_append]
  rfl

/-- The tokens written for a letter by the loop for `Φ₅` are computable from the state in
polynomial time. -/
theorem polyTime_emit5 (a : M.Letter) : PolyTime (emit5 a) := by
  have hl : PolyTime (lefts : List (Bool ⊕ Unit) → List Bool) := polyTime_filterMap _
  have hr : PolyTime (rights : List (Bool ⊕ Unit) → List Unit) := polyTime_filterMap _
  have hzero : PolyTime (fun s : List (Bool ⊕ Unit) => (rights s).map fun _ => false) :=
    polyTime_comp hr (polyTime_map _)
  have hpad : PolyTime (fun s : List (Bool ⊕ Unit) =>
      ((lefts s ++ (rights s).map fun _ => false).take (rights s).length).reverse) :=
    polyTime_comp (polyTime_take_length (polyTime_append hl hzero) hr) polyTime_reverse
  exact polyTime_cons _ (polyTime_cons _ (polyTime_cons _ (polyTime_cons _ (polyTime_cons _
    (polyTime_cons _ (polyTime_append
      (polyTime_append_const (polyTime_numbered _ digit hzero) [Token.verum])
      (polyTime_append (polyTime_append_const (polyTime_numbered _ digit hpad) [Token.verum])
        (polyTime_const _))))))))

/-- The loop for `Φ₅` writes one conjunct for every letter. -/
theorem mapAccum_phi5 (N : ℕ) (l : List M.Letter) (i : ℕ) (o : List Token) :
    mapAccum (fun _ s => upd5 s) emit5 l (st5 N i) o =
      (st5 N (i + l.length), o ++ withIdx (row5 N) i l) := by
  induction l generalizing i o with
  | nil => simp [withIdx]
  | cons a l ih =>
      rw [MapAccum.mapAccum_cons, upd5_st5, emit5_st5, ih]
      simp only [withIdx, List.length_cons, List.append_assoc]
      rw [Nat.add_assoc, Nat.add_comm 1]

/-- The formula `Φ₅`, for `N = p(n)`. -/
theorem pt_phi5 (p : Polynomial ℕ) : PT M (fun u => phi5 M u (p.eval u.length)) := by
  have hupd : PolyTime upd5 := polyTime_onLeft polyTime_binSucc
  have hinit : PolyTime (fun u : List M.Letter => st5 (p.eval u.length) 0) :=
    polyTime_of_eq (polyTime_comp (polyTime_replicate_eval p ()) (polyTime_map Sum.inr))
      fun u => by simp [st5]
  refine polyTime_of_eq (polyTime_append_const (polyTime_mapAccum
    (update := fun _ s => upd5 s) (fun _ => hupd) (emit := emit5) polyTime_emit5 (ctr := id)
    polyTime_id hinit (q := X + p) fun u j _ => ?_) [Token.verum]) fun u => ?_
  · have h := mapAccum_phi5 (p.eval u.length) ((id u).take j) 0 []
    rw [← MapAccum.mapAccum_fst (emit := emit5) (o := []), h]
    have h₁ := length_bits_le ((id u).take j).length
    have h₂ : ((id u).take j).length ≤ u.length := by
      rw [List.length_take]
      exact Nat.min_le_right _ _
    simp only [st5, List.length_append, List.length_map, List.length_replicate, eval_add,
      eval_X, Nat.zero_add]
    omega
  · rw [tk_phi5, id, mapAccum_phi5]
    rfl

/-! ### The sentence -/

/-- The sentence `φ_{M,u}`, for `N = p(n)`. -/
theorem pt_phiRun (p : Polynomial ℕ) (t₁ t₂ : M.State → M.Letter → M.Transition)
    (rej : M.State) : PT M (fun u => phiRun M t₁ t₂ rej u (p.eval u.length)) :=
  (((PT.const (phi1 M)).and ((pt_phi2 p).and ((PT.const (phi3 M)).and ((pt_phi4 p).and
    ((pt_phi5 p).and ((pt_phi6 p).and ((pt_phi7 p).and ((PT.const (phi8 M rej)).and
      (PT.const Formula.verum))))))))).and
    (PT.bigAnd_flatMap (statesOf M .existential) (List.finRange M.numLetters)
      (fun q a u => phiEx (p.eval u.length) q a (t₁ q a) (t₂ q a))
      fun q a => pt_phiEx p q a _ _)).and
    (PT.bigAnd_flatMap (statesOf M .universal) (List.finRange M.numLetters)
      (fun q a u => phiAll (p.eval u.length) q a (t₁ q a) (t₂ q a))
      fun q a => pt_phiAll p q a _ _)

/-- The code of the sentence, with the names numbered by `enc`, is computable in polynomial
time. -/
theorem polyTime_code (M : ATM) (t₁ t₂ : M.State → M.Letter → M.Transition) (rej : M.State)
    (k r : ℕ) :
    PolyTime (fun u : List M.Letter =>
      code (number (enc M) Empty.elim (phiRun M t₁ t₂ rej u (u.length ^ k + r)))) := by
  refine polyTime_of_eq (polyTime_flatMap_comp (pt_phiRun (X ^ k + C r) t₁ t₂ rej) Token.bits)
    fun u => ?_
  have hp : (X ^ k + C r : Polynomial ℕ).eval u.length = u.length ^ k + r := by simp
  show (tk (phiRun M t₁ t₂ rej u ((X ^ k + C r : Polynomial ℕ).eval u.length))).flatMap
    Token.bits = _
  rw [hp]
  rfl

/-! ### The sentence recognising configuration trees -/

/-- Existential quantifications. -/
theorem PT.ex (hF : PT M F) (v : Var) : PT M (fun u => Formula.ex v (F u)) := by
  exact polyTime_cons Token.ex (polyTime_cons (varToken v) hF)

/-- The first conjunct of `φ_tree`, for `N = p(n)`. -/
theorem pt_phiRoot (p : Polynomial ℕ) :
    PT M (fun u => (phiRoot (p.eval u.length) : Fm (Aux M))) :=
  (((pt_valEq p (bitFamily_D M) Term.x (fun _ => 0) (polyTime_bitword_zero p)).and
    (pt_valEq p (bitFamily_C M) Term.x (fun _ => 0) (polyTime_bitword_zero p))).and
    (PT.const (Formula.neg (unary Name.L Term.x)))).ex Var.x

/-- The second conjunct of `φ_tree`, for `N = p(n)`. -/
theorem pt_phiNext (p : Polynomial ℕ) :
    PT M (fun u => (phiNext (p.eval u.length) : Fm (Aux M))) :=
  ((pt_valEq p (bitFamily_C M) Term.x (fun u => 2 ^ p.eval u.length - 1)
    (polyTime_bitword_ones p)).neg.imp
    (((((PT.const (desc Term.x Term.y)).and (pt_valSame p (bitFamily_D M) Term.y Term.x)).and
      (pt_valSucc p (bitFamily_C M) Term.x Term.y)).and
      (PT.const (Formula.iff (unary Name.L Term.x) (unary Name.L Term.y)))).ex Var.y)).all Var.x

/-- The formula `∃y (x ↓⁺ y ∧ D(y) = D(x) + 1 ∧ C(y) = 0 ∧ μ(y))`, for `N = p(n)`. -/
theorem pt_phiChild (p : Polynomial ℕ) (μ : Fm (Aux M)) :
    PT M (fun u => phiChild (p.eval u.length) μ) :=
  ((((PT.const (desc Term.x Term.y)).and (pt_valSucc p (bitFamily_D M) Term.x Term.y)).and
    (pt_valEq p (bitFamily_C M) Term.y (fun _ => 0) (polyTime_bitword_zero p))).and
    (PT.const μ)).ex Var.y

/-- The third conjunct of `φ_tree`, for `N = p(n)`. -/
theorem pt_phiChildren (p : Polynomial ℕ) :
    PT M (fun u => (phiChildren (p.eval u.length) : Fm (Aux M))) :=
  (((pt_valEq p (bitFamily_C M) Term.x (fun u => 2 ^ p.eval u.length - 1)
    (polyTime_bitword_ones p)).and
    (pt_valEq p (bitFamily_D M) Term.x (fun u => 2 ^ p.eval u.length - 1)
      (polyTime_bitword_ones p)).neg).imp
    ((pt_phiChild p (unary Name.L Term.y)).and
      (pt_phiChild p (Formula.neg (unary Name.L Term.y))))).all Var.x

/-- The sentence `φ_tree`, for `N = p(n)`. -/
theorem pt_phiTree (p : Polynomial ℕ) :
    PT M (fun u => (phiTree (p.eval u.length) : Fm (Aux M))) :=
  ((pt_phiRoot p).and (pt_phiNext p)).and (pt_phiChildren p)

/-- The code of `φ_tree`, with the names numbered by `enc`, is computable in polynomial
time. -/
theorem polyTime_code_tree (M : ATM) (k r : ℕ) :
    PolyTime (fun u : List M.Letter =>
      code (number (enc M) Empty.elim (phiTree (u.length ^ k + r) : Fm (Aux M)))) := by
  refine polyTime_of_eq (polyTime_flatMap_comp (pt_phiTree (M := M) (X ^ k + C r)) Token.bits)
    fun u => ?_
  have hp : (X ^ k + C r : Polynomial ℕ).eval u.length = u.length ^ k + r := by simp
  show (tk (phiTree ((X ^ k + C r : Polynomial ℕ).eval u.length) : Fm (Aux M))).flatMap
    Token.bits = _
  rw [hp]
  rfl

end RunFormulaSize

/-- Paper: "Clearly, φ_{M,u} is computable in time polynomial in |M| and N."
Paper uses: Lax238815.PolynomialSize.comparisons_size
The sentence cites nothing; that it rests on the polynomial size of the comparisons, stated
earlier in the same appendix, is a reading.
The statement is the size part of the sentence, uniformly in the machine; the time bound, for
a fixed machine, is the part on `φ_{M,u}` of the principal statement of this module, proved in
`step2`. -/
theorem RunFormulaSize.step1 :
    ∃ c d : ℕ, ∀ (M : ATM) (t₁ t₂ : M.State → M.Letter → M.Transition) (rej : M.State)
      (u : List M.Letter) (N : ℕ),
      (phiRun M t₁ t₂ rej u N).size ≤
        c * (M.numStates + M.numLetters + u.length + N + 1) ^ d := by
  obtain ⟨c₀, d₀, hcmp⟩ := Lax238815.PolynomialSize.comparisons_size
  refine ⟨294 * (c₀ + 1) ^ 3, 3 * (d₀ + 1), fun M t₁ t₂ rej u N => ?_⟩
  -- not in the paper: a constant `ℓ ≥ 2 ^ N` in a comparison is read modulo `2 ^ N`
  have hK : RunFormulaSize.CmpBound (Aux M) N (c₀ * (N + 1) ^ d₀) := by
    intro B hB ℓ s t
    have h := hcmp N B hB (ℓ % 2 ^ N) (Nat.mod_lt _ (by positivity)) s t
    rw [RunFormulaSize.valEq_mod, RunFormulaSize.valGe_mod] at h
    exact h
  have hsize := RunFormulaSize.size_phiRun_le hK t₁ t₂ rej u
  set X := M.numStates + M.numLetters + u.length + N + 1 with hX
  set Z := (c₀ + 1) * X ^ (d₀ + 1) with hZ
  have hX1 : 1 ≤ X := by omega
  have hXpow : X ≤ X ^ (d₀ + 1) := Nat.le_self_pow (by omega) X
  have hXZ : X ≤ Z := hXpow.trans (Nat.le_mul_of_pos_left _ (by omega))
  have hKZ : c₀ * (N + 1) ^ d₀ ≤ Z := by
    have h₁ : (N + 1) ^ d₀ ≤ X ^ d₀ := Nat.pow_le_pow_left (by omega) d₀
    have h₂ : X ^ d₀ ≤ X ^ (d₀ + 1) := Nat.pow_le_pow_right hX1 (by omega)
    exact Nat.mul_le_mul (by omega) (h₁.trans h₂)
  have hS : M.numStates ≤ Z := le_trans (by omega) hXZ
  have hL : M.numLetters ≤ Z := le_trans (by omega) hXZ
  have hn : u.length ≤ Z := le_trans (by omega) hXZ
  have hZ1 : 1 ≤ Z := hX1.trans hXZ
  have hZ2 : Z ≤ Z * Z := Nat.le_mul_self Z
  have hZ3 : Z * Z ≤ Z * Z * Z := Nat.le_mul_of_pos_right _ (by omega)
  have hLL := Nat.mul_le_mul hL hL
  have hSS := Nat.mul_le_mul hS hS
  have hnK := Nat.mul_le_mul hn hKZ
  have hSL := Nat.mul_le_mul hS hL
  have hSLK := Nat.mul_le_mul hSL hKZ
  have hfinal : 294 * (c₀ + 1) ^ 3 * X ^ (3 * (d₀ + 1)) = 294 * (Z * Z * Z) := by
    rw [hZ, pow_mul']
    ring
  rw [hfinal]
  nlinarith

/-- Not in the paper: the numbering `enc` of the predicate names is injective, so that a code
determines its sentence. The paper's symbols are distinct symbols.
Paper uses: none -/
theorem RunFormulaSize.enc_injective (M : ATM) :
    Function.Injective (RunFormulaSize.enc M) := by
  intro P Q h
  rcases P with i | i | _ | _ | (a | q | _) <;> rcases Q with j | j | _ | _ | (b | p | _) <;>
    simp only [RunFormulaSize.enc] at h <;>
    first
      | rfl
      | (exfalso; omega)
      | (have h' : i = j := by omega
         subst h'
         rfl)
      | (have h' : a = b := Fin.ext (by omega)
         subst h'
         rfl)
      | (have h' : q = p := Fin.ext (by omega)
         subst h'
         rfl)

/-- Paper: "Clearly, φ_{M,u} is computable in time polynomial in |M| and N. As M is fixed, and
k and r do not depend on u, this time is polynomial in n."
Paper uses: none
The time bound of the first sentence, for the fixed machine, is proved here; neither the size
bound of this module nor the size bound of the comparisons gives it, so the reading of `step1`
is not used. The code is taken with the names numbered by `enc`. -/
theorem RunFormulaSize.step2 (M : ATM) (t₁ t₂ : M.State → M.Letter → M.Transition)
    (rej : M.State) (k r : ℕ) :
    PolyTime (fun u : List M.Letter =>
      code (number (RunFormulaSize.enc M) Empty.elim
        (phiRun M t₁ t₂ rej u (u.length ^ k + r)))) := by
  exact RunFormulaSize.polyTime_code M t₁ t₂ rej k r

/-- Not in the paper: the code of `φ_tree`, for `N = n^k + r` and with the names numbered by
`enc` as those of `φ_{M,u}`, is computable from `u` in polynomial time. The paper's two
sentences speak of `φ_{M,u}` only; the proof of Theorem 5.1 takes it for granted, where the
sentence `ψ_u` arising from `φ_tree ∧ φ_{M,u}` is said to be computable in polynomial time.
The sentence `φ_tree` is given explicitly and is built from a fixed number of atoms and of
comparisons of depths and positions, so a machine writes it as it writes the conjuncts of
`φ_{M,u}`.
Paper uses: none -/
theorem RunFormulaSize.phiTree_polyTime (M : ATM) (k r : ℕ) :
    PolyTime (fun u : List M.Letter =>
      code (number (RunFormulaSize.enc M) Empty.elim
        (phiTree (u.length ^ k + r) : Fm (Aux M)))) := by
  exact RunFormulaSize.polyTime_code_tree M k r

/--
---
conclusion: Lax238815.RunFormulaSize.phi_run_size
assumptions:
  - Lax238815.PolynomialSize.comparisons_size
---
The statement bounds the size of `φ_{M,u}`: it is the size part of the sentence, uniformly in
the machine, as in `step1`. The paper states this without proof. The evident argument: the
sentence consists of polynomially many comparisons, each of size polynomial in `N`, and of
polynomially many further symbols.
-/
theorem RunFormulaSize.phi_run_size :
    ∃ c d : ℕ, ∀ (M : ATM) (t₁ t₂ : M.State → M.Letter → M.Transition) (rej : M.State)
      (u : List M.Letter) (N : ℕ),
      (phiRun M t₁ t₂ rej u N).size ≤
        c * (M.numStates + M.numLetters + u.length + N + 1) ^ d := by
  -- paper: "Clearly, φ_{M,u} is computable in time polynomial in |M| and N."
  have h := Lax238815Proofs.RunFormulaSize.step1
  exact h

/--
---
conclusion: Lax238815.RunFormulaSize.phi_run_polyTime
---
The paper states the part on `φ_{M,u}` without proof. The evident argument: for a fixed
machine, the code of the sentence is written conjunct by conjunct by a machine that counts up
to `N = n^k + r` and up to `n`. Not in the paper: the injective numbering of the names and the
part on `φ_tree`, which the statement adds; the paper's two sentences speak of `φ_{M,u}` only.
The numbering is fixed first, and the code of `φ_tree` is written by the same means.
-/
theorem RunFormulaSize (M : ATM) (t₁ t₂ : M.State → M.Letter → M.Transition)
    (rej : M.State) (k r : ℕ) :
    ∃ e : Name (Aux M) → ℕ, Function.Injective e ∧
      PolyTime (fun u : List M.Letter =>
        code (number e Empty.elim (phiRun M t₁ t₂ rej u (u.length ^ k + r)))) ∧
      PolyTime (fun u : List M.Letter =>
        code (number e Empty.elim (phiTree (u.length ^ k + r) : Fm (Aux M)))) := by
  -- not in the paper: the predicate names are numbered once, by the injective numbering
  -- `enc`, for all sentences over them; the paper's symbols are the same in every sentence
  have he := Lax238815Proofs.RunFormulaSize.enc_injective M
  -- paper: "Clearly, φ_{M,u} is computable in time polynomial in |M| and N.
  -- As M is fixed, and k and r do not depend on u, this time is polynomial in n."
  have hrun := Lax238815Proofs.RunFormulaSize.step2 M t₁ t₂ rej k r
  -- not in the paper: the statement also asks for the code of `φ_tree` under the same
  -- numbering, and the paper's two sentences speak of `φ_{M,u}` only; `φ_tree` is built from
  -- a fixed number of atoms and of comparisons of the kinds that occur in `φ_{M,u}`
  have htree := Lax238815Proofs.RunFormulaSize.phiTree_polyTime M k r
  exact ⟨Lax238815Proofs.RunFormulaSize.enc M, he, hrun, htree⟩

end Lax238815Proofs
