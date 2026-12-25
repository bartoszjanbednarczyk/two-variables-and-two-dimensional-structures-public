import Mathlib.Data.Set.Finite.Basic
import Lax238815Proofs.CodeFacts.Recogniser

/-!
# The distinguished symbols of a formula, read off its code

Whether the distinguished symbols of a formula belong to a given set can be read off the
tokens of the formula by one pass from left to right: after the token of an order or of a
successor relation the digits of its index are collected, and at the stop token the symbol
is looked up in a table. If the table is primitive recursive, for instance because the set
is finite, the pass is primitive recursive. Hence the formulas of a decidable set whose
distinguished symbols belong to a finite set form a decidable set.

The pass is only meant for the tokens of formulas; on other lists of tokens its result has
no meaning.
-/

namespace Lax238815Proofs.CodeFacts

open Lax434930.PolynomialTime Lax238815.Syntax Lax238815.SentenceCodes Lax238815.Numbering

/-- A distinguished symbol as it is read by the pass: whether it is a successor relation,
and the binary digits of its index, the most significant one first. -/
def encOrd : OrdSym → Bool × List Bool
  | .le i => (false, (Nat.bits i).reverse)
  | .succ i => (true, (Nat.bits i).reverse)

/-- A number is determined by its binary digits. -/
theorem nat_bits_injective : Function.Injective Nat.bits := fun n m h =>
  (numTokens_append_inj (r := []) (r' := []) (by simp [numTokens, h])).1

/-- Different distinguished symbols are read differently. -/
theorem encOrd_injective : Function.Injective encOrd := by
  rintro (i | i) (j | j) h <;> simp only [encOrd, Prod.mk.injEq, List.reverse_inj,
    reduceCtorEq, false_and, true_and] at h
  · rw [nat_bits_injective h]
  · rw [nat_bits_injective h]

/-- The state of the pass: the distinguished symbol whose index is being read, if any, with
the digits read so far, the last one first; and whether all symbols met so far were in the
table. -/
abbrev OrdState := Option (Bool × List Bool) × Bool

/-- One step of the pass. -/
def ordStep (tbl : Bool × List Bool → Bool) (s : OrdState) : Token → OrdState
  | .le => (some (false, []), s.2)
  | .succ => (some (true, []), s.2)
  | .zero => (s.1.map fun x => (x.1, false :: x.2), s.2)
  | .one => (s.1.map fun x => (x.1, true :: x.2), s.2)
  | .stop => (none, s.2 && (match s.1 with
      | none => true
      | some x => tbl x))
  | _ => s

/-- The state of the pass after a list of tokens. -/
def ordScan (tbl : Bool × List Bool → Bool) (s : OrdState) (ts : List Token) : OrdState :=
  ts.foldl (ordStep tbl) s

variable {tbl : Bool × List Bool → Bool}

/-- The pass over a list of tokens followed by another. -/
theorem ordScan_append (s : OrdState) (u v : List Token) :
    ordScan tbl s (u ++ v) = ordScan tbl (ordScan tbl s u) v :=
  List.foldl_append

/-- Outside the index of a distinguished symbol, digits and the stop token change
nothing. -/
theorem ordScan_digits_idle (ok : Bool) (l : List Bool) :
    ordScan tbl (none, ok) (l.map digit ++ [Token.stop]) = (none, ok) := by
  induction l with
  | nil => simp [ordScan, ordStep]
  | cons b l ih => cases b <;> exact ih

/-- Outside the index of a distinguished symbol, the tokens of a number change nothing. -/
theorem ordScan_num (ok : Bool) (n : ℕ) : ordScan tbl (none, ok) (numTokens n) = (none, ok) :=
  ordScan_digits_idle ok _

/-- Inside the index of a distinguished symbol, the digits are collected, and at the stop
token the symbol is looked up in the table. -/
theorem ordScan_digits_acc (k ok : Bool) (acc l : List Bool) :
    ordScan tbl (some (k, acc), ok) (l.map digit ++ [Token.stop]) =
      (none, ok && tbl (k, l.reverse ++ acc)) := by
  induction l generalizing acc with
  | nil => rfl
  | cons b l ih =>
    cases b
    · exact (ih (false :: acc)).trans (by simp)
    · exact (ih (true :: acc)).trans (by simp)

/-- The tokens of a distinguished symbol are passed with a look-up of the symbol in the
table. -/
theorem ordScan_ord (ok : Bool) (o : OrdSym) :
    ordScan tbl (none, ok) (ordTokens o) = (none, ok && tbl (encOrd o)) := by
  cases o with
  | le i => exact (ordScan_digits_acc false ok [] _).trans (by simp [encOrd])
  | succ i => exact (ordScan_digits_acc true ok [] _).trans (by simp [encOrd])

/-- The tokens of a term change nothing. -/
theorem ordScan_term (ok : Bool) (t : Term ℕ) :
    ordScan tbl (none, ok) (termTokens t) = (none, ok) := by
  cases t with
  | var v => cases v <;> rfl
  | const c => exact ordScan_num ok c

/-- The tokens of a list of terms change nothing. -/
theorem ordScan_terms (ok : Bool) (ts : List (Term ℕ)) :
    ordScan tbl (none, ok) (ts.flatMap termTokens) = (none, ok) := by
  induction ts with
  | nil => rfl
  | cons t ts ih => rw [List.flatMap_cons, ordScan_append, ordScan_term, ih]

/-- The distinguished symbols of a formula are in a set exactly if those of its atoms
are. -/
theorem ordSyms_subset_iff {φ : Formula ℕ ℕ} {O : Set OrdSym} :
    φ.ordSyms ⊆ O ↔ ∀ a ∈ φ.atoms, ∀ o s t, a = Atom.ord o s t → o ∈ O := by
  constructor
  · rintro h a ha o s t rfl
    exact h ⟨s, t, ha⟩
  · rintro h o ⟨s, t, ha⟩
    exact h _ ha o s t rfl

/-- The pass over the tokens of a formula: nothing changes, except that the result records
whether the distinguished symbols of the formula are in the set of the table. -/
theorem ordScan_tokens {O : Set OrdSym} (htbl : ∀ o, tbl (encOrd o) = true ↔ o ∈ O)
    (φ : Formula ℕ ℕ) :
    ∃ c : Bool, (c = true ↔ φ.ordSyms ⊆ O) ∧
      ∀ ok, ordScan tbl (none, ok) (tokens φ) = (none, ok && c) := by
  induction φ with
  | verum => exact ⟨true, by simp [ordSyms_subset_iff, Formula.atoms], fun ok => by simp; rfl⟩
  | atom a =>
    rcases a with ⟨s, t⟩ | ⟨o, s, t⟩ | ⟨P, ts⟩
    · refine ⟨true, by simp [ordSyms_subset_iff, Formula.atoms], fun ok => ?_⟩
      have h : tokens (.atom (.eq s t)) = [Token.eq] ++ (termTokens s ++ termTokens t) := rfl
      rw [h, ordScan_append, ordScan_append]
      have h₁ : ordScan tbl (none, ok) [Token.eq] = (none, ok) := rfl
      rw [h₁, ordScan_term, ordScan_term, Bool.and_true]
    · refine ⟨tbl (encOrd o), by simp [ordSyms_subset_iff, Formula.atoms, htbl], fun ok => ?_⟩
      have h : tokens (.atom (.ord o s t)) = ordTokens o ++ (termTokens s ++ termTokens t) :=
        rfl
      rw [h, ordScan_append, ordScan_append, ordScan_ord, ordScan_term, ordScan_term]
    · refine ⟨true, by simp [ordSyms_subset_iff, Formula.atoms], fun ok => ?_⟩
      have h : tokens (.atom (.rel P ts)) =
          [Token.rel] ++ (numTokens P ++ (ts.flatMap termTokens ++ [Token.stop])) := rfl
      rw [h, ordScan_append, ordScan_append, ordScan_append]
      have h₁ : ordScan tbl (none, ok) [Token.rel] = (none, ok) := rfl
      rw [h₁, ordScan_num, ordScan_terms]
      simp [ordScan, ordStep]
  | neg φ ih =>
    obtain ⟨c, hc, h⟩ := ih
    refine ⟨c, by simpa [ordSyms_subset_iff, Formula.atoms] using hc, fun ok => ?_⟩
    exact h ok
  | and φ ψ ih₁ ih₂ =>
    obtain ⟨c₁, hc₁, h₁⟩ := ih₁
    obtain ⟨c₂, hc₂, h₂⟩ := ih₂
    refine ⟨c₁ && c₂, ?_, fun ok => ?_⟩
    · rw [Bool.and_eq_true, hc₁, hc₂]
      simp only [ordSyms_subset_iff, Formula.atoms, Set.mem_union, or_imp, forall_and]
    · have h : tokens (.and φ ψ) = [Token.and] ++ (tokens φ ++ tokens ψ) := rfl
      rw [h, ordScan_append, ordScan_append]
      have h₀ : ordScan tbl (none, ok) [Token.and] = (none, ok) := rfl
      rw [h₀, h₁, h₂, Bool.and_assoc]
  | or φ ψ ih₁ ih₂ =>
    obtain ⟨c₁, hc₁, h₁⟩ := ih₁
    obtain ⟨c₂, hc₂, h₂⟩ := ih₂
    refine ⟨c₁ && c₂, ?_, fun ok => ?_⟩
    · rw [Bool.and_eq_true, hc₁, hc₂]
      simp only [ordSyms_subset_iff, Formula.atoms, Set.mem_union, or_imp, forall_and]
    · have h : tokens (.or φ ψ) = [Token.or] ++ (tokens φ ++ tokens ψ) := rfl
      rw [h, ordScan_append, ordScan_append]
      have h₀ : ordScan tbl (none, ok) [Token.or] = (none, ok) := rfl
      rw [h₀, h₁, h₂, Bool.and_assoc]
  | ex v φ ih =>
    obtain ⟨c, hc, h⟩ := ih
    refine ⟨c, by simpa [ordSyms_subset_iff, Formula.atoms] using hc, fun ok => ?_⟩
    cases v <;> exact h ok
  | all v φ ih =>
    obtain ⟨c, hc, h⟩ := ih
    refine ⟨c, by simpa [ordSyms_subset_iff, Formula.atoms] using hc, fun ok => ?_⟩
    cases v <;> exact h ok
  | exGe n v φ ih =>
    obtain ⟨c, hc, h⟩ := ih
    refine ⟨c, by simpa [ordSyms_subset_iff, Formula.atoms] using hc, fun ok => ?_⟩
    have h' : tokens (.exGe n v φ) =
        [Token.exGe] ++ (numTokens n ++ ([varToken v] ++ tokens φ)) := rfl
    rw [h', ordScan_append, ordScan_append, ordScan_append]
    have h₀ : ordScan tbl (none, ok) [Token.exGe] = (none, ok) := rfl
    have h₁ : ordScan tbl (none, ok) [varToken v] = (none, ok) := by cases v <;> rfl
    rw [h₀, ordScan_num, h₁, h]

/-- The pass over the tokens of a formula succeeds exactly if the distinguished symbols of
the formula are in the set of the table. -/
theorem ordScan_tokens_iff {O : Set OrdSym} (htbl : ∀ o, tbl (encOrd o) = true ↔ o ∈ O)
    (φ : Formula ℕ ℕ) :
    (ordScan tbl (none, true) (tokens φ)).2 = true ↔ φ.ordSyms ⊆ O := by
  obtain ⟨c, hc, h⟩ := ordScan_tokens htbl φ
  rw [h, ← hc]
  simp

section Primrec

attribute [local instance] tokenPrimcodable tokenFinite tokenDecEq

/-- One step of the pass is primitive recursive if the table is. -/
theorem ordStep_primrec (htbl : Primrec tbl) : Primrec₂ (ordStep tbl) := by
  have hpush : ∀ d : Bool, Primrec fun q : OrdState × Token =>
      (q.1.1.map fun x => (x.1, d :: x.2), q.1.2) := fun d =>
    (Primrec.option_map (Primrec.fst.comp Primrec.fst)
      ((Primrec.fst.comp Primrec.snd).pair
        (Primrec.list_cons.comp (Primrec.const d) (Primrec.snd.comp Primrec.snd))).to₂).pair
      (Primrec.snd.comp Primrec.fst)
  have hstart : ∀ k : Bool, Primrec fun q : OrdState × Token =>
      (some (k, ([] : List Bool)), q.1.2) := fun k =>
    (Primrec.const (some (k, []))).pair (Primrec.snd.comp Primrec.fst)
  have hstop : Primrec fun q : OrdState × Token =>
      ((none : Option (Bool × List Bool)),
        q.1.2 && Option.casesOn (motive := fun _ => Bool) q.1.1 true fun x => tbl x) :=
    (Primrec.const none).pair (Primrec.and.comp (Primrec.snd.comp Primrec.fst)
      (Primrec.option_casesOn (Primrec.fst.comp Primrec.fst) (Primrec.const true)
        (htbl.comp Primrec.snd).to₂))
  have heq : ∀ t : Token, PrimrecPred fun q : OrdState × Token => q.2 = t := fun t =>
    Primrec.eq.comp Primrec.snd (Primrec.const t)
  refine (Primrec.ite (heq .le) (hstart false) (Primrec.ite (heq .succ) (hstart true)
    (Primrec.ite (heq .zero) (hpush false) (Primrec.ite (heq .one) (hpush true)
      (Primrec.ite (heq .stop) hstop Primrec.fst))))).of_eq fun q => ?_
  obtain ⟨⟨m, ok⟩, t⟩ := q
  cases t <;> cases m <;> simp [ordStep]

/-- The pass is primitive recursive if the table is. -/
theorem ordScan_primrec (htbl : Primrec tbl) : Primrec₂ (ordScan tbl) :=
  Primrec.list_foldl Primrec.snd Primrec.fst
    ((ordStep_primrec htbl).comp (Primrec.fst.comp Primrec.snd)
      (Primrec.snd.comp Primrec.snd)).to₂

/-- Whether the pass succeeds on the tokens of a word is a primitive recursive test, if the
table is primitive recursive. -/
theorem primrecPred_ordScan_toks (htbl : Primrec tbl) :
    PrimrecPred fun w : Word => (ordScan tbl (none, true) (toks w)).2 = true :=
  Primrec.eq.comp
    (Primrec.snd.comp ((ordScan_primrec htbl).comp (Primrec.const (none, true)) toks_primrec))
    (Primrec.const true)

end Primrec

/-- Membership in a finite set is a primitive recursive test. -/
theorem primrecPred_mem_of_finite {α : Type} [Primcodable α] {s : Set α} (hs : s.Finite) :
    PrimrecPred fun a => a ∈ s := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨fun a => .isFalse (Set.notMem_empty a), Primrec.const false⟩
  | @insert a s _ _ ih =>
    exact ((Primrec.eq.comp Primrec.id (Primrec.const a)).or ih).of_eq fun x =>
      Set.mem_insert_iff.symm

/-- A finite set of distinguished symbols has a primitive recursive table. -/
theorem exists_table_of_finite {O : Set OrdSym} (hO : O.Finite) :
    ∃ tbl : Bool × List Bool → Bool,
      Primrec tbl ∧ ∀ o, tbl (encOrd o) = true ↔ o ∈ O := by
  obtain ⟨inst, hprim⟩ := primrecPred_mem_of_finite (hO.image encOrd)
  refine ⟨fun x => @decide (x ∈ encOrd '' O) (inst x), hprim, fun o => ?_⟩
  simp [encOrd_injective.mem_set_image]

variable {F : Set (Formula ℕ ℕ)} {O : Set OrdSym}

/-- The formulas of a decidable set whose distinguished symbols belong to a set with a
primitive recursive table form a decidable set. -/
theorem decidableSet_sep_ordSyms_of_table (hF : DecidableSet F) (htbl : Primrec tbl)
    (h : ∀ o, tbl (encOrd o) = true ↔ o ∈ O) :
    DecidableSet {φ | φ ∈ F ∧ φ.ordSyms ⊆ O} :=
  decidableSet_sep hF (primrecPred_ordScan_toks htbl).computablePred fun φ _ => by
    rw [toks_code]
    exact (ordScan_tokens_iff h φ).symm

/-- The formulas of a decidable set whose distinguished symbols belong to a finite set form
a decidable set. -/
theorem decidableSet_sep_ordSyms (hF : DecidableSet F) (hO : O.Finite) :
    DecidableSet {φ | φ ∈ F ∧ φ.ordSyms ⊆ O} := by
  obtain ⟨tbl, htbl, h⟩ := exists_table_of_finite hO
  exact decidableSet_sep_ordSyms_of_table hF htbl h

end Lax238815Proofs.CodeFacts
