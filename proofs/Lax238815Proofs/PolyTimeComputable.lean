import Mathlib.Computability.Halting
import Lax238815.PolynomialTime
import Lax238815Proofs.Computable.NumericPrimrec
import Lax238815Proofs.Computable.BoundedSearch

/-!
# Functions computed by Turing machines are computable

A function computed by one of mathlib's finite multi-stack Turing machines is computable in
mathlib's sense, that is, partial recursive and total; if the machine works within a
primitive recursive time bound, for instance a polynomial, the function is even primitive
recursive. The proof runs the machine on numeric configurations, on which one step is a
primitive recursive function, and reads the output off a halted configuration: the first one
found by search in general, and the one reached after the time bound if there is one.

Consequences for polynomial-time functions, reductions and procedures: a function
computable in polynomial time is computable; decidability pulls back along polynomial-time
reductions; the pairing of an input with a guess is computable; and whether a
nondeterministic polynomial-time procedure has a run whose output passes a decidable test
is decidable.
-/

namespace Lax238815Proofs.PolyTimeComputable

open Turing
open Lax238815.PolynomialTime Lax434930.PolynomialTime Lax434930.Certificates
open Lax238815Proofs.Computable.NumericMachine Lax238815Proofs.Computable.NumericPrimrec
open Lax238815Proofs.Computable.BoundedSearch

section Machines

variable {α β αΓ βΓ : Type} [Primcodable α] [Primcodable β] [Primcodable αΓ] [Primcodable βΓ]
  {ea : α → List αΓ} {eb : β → List βΓ} {f : α → β}

omit [Primcodable βΓ] in
/-- For a machine with an input and an output alphabet, the numeric configuration reached
from the initial configuration of an input word is a primitive recursive function of the
word and the number of steps. -/
theorem iterate_start_primrec (c : TM2ComputableAux αΓ βΓ) :
    Primrec fun p : List αΓ × ℕ => (step c.tm)^[p.2] (start c p.1) :=
  (iterate_step_primrec c.tm).comp (((start_primrec c).comp Primrec.fst).pair Primrec.snd)

/-- If a machine with an input and an output alphabet outputs the encoding of `f a` on the
encoding of every `a`, then `f` is computable, provided that the encoding of the arguments
is computable and the encoding of the values has a computable left inverse. -/
theorem computable_of_outputs (c : TM2ComputableAux αΓ βΓ)
    (hout : ∀ a, Nonempty (TM2Outputs c.tm (List.map c.inputAlphabet.invFun (ea a))
      (some (List.map c.outputAlphabet.invFun (eb (f a))))))
    (hea : Computable ea) {db : List βΓ → β} (hdb : Computable db)
    (hinv : ∀ b, db (eb b) = b) : Computable f := by
  -- the two functions are named explicitly: unification does not find them in reasonable time
  have hiter : Computable fun p : α × ℕ => (step c.tm)^[p.2] (start c (ea p.1)) :=
    Computable.comp (f := fun p : List αΓ × ℕ => (step c.tm)^[p.2] (start c p.1))
      (g := fun p : α × ℕ => (ea p.1, p.2)) (iterate_start_primrec c).to_comp
      ((hea.comp Computable.fst).pair Computable.snd)
  have hhalt : ComputablePred fun p : α × ℕ =>
      ((step c.tm)^[p.2] (start c (ea p.1))).1 = none := by
    refine ComputablePred.computable_iff.2
      ⟨fun p => !((step c.tm)^[p.2] (start c (ea p.1))).1.isSome, ?_, ?_⟩
    · exact Primrec.not.to_comp.comp
        (Primrec.option_isSome.to_comp.comp (Computable.fst.comp hiter))
    · funext p
      rcases h : ((step c.tm)^[p.2] (start c (ea p.1))).1 with _ | l <;> simp [h]
  have hex : ∀ a, ∃ n, ((step c.tm)^[n] (start c (ea a))).1 = none := fun a =>
    let ⟨h⟩ := hout a
    ⟨_, halted_iterate h le_rfl⟩
  have hfind : Computable fun a => Nat.find (hex a) :=
    Computable.find (P := fun a n => ((step c.tm)^[n] (start c (ea a))).1 = none) hhalt hex
  have hcomp : Computable fun a =>
      db (result c ((step c.tm)^[Nat.find (hex a)] (start c (ea a)))) :=
    hdb.comp ((result_primrec c).to_comp.comp
      (hiter.comp (Computable.id.pair hfind)))
  exact hcomp.of_eq fun a => by
    obtain ⟨h⟩ := hout a
    rw [result_iterate h (Nat.find_spec (hex a)), hinv]

/-- A function computed by a Turing machine is computable, provided that the encoding of
the arguments is computable and the encoding of the values has a computable left
inverse. -/
theorem computable_of_tm2Computable (h : TM2Computable ea eb f) (hea : Computable ea)
    {db : List βΓ → β} (hdb : Computable db) (hinv : ∀ b, db (eb b) = b) : Computable f :=
  computable_of_outputs h.toTM2ComputableAux (fun a => ⟨h.outputsFun a⟩) hea hdb hinv

/-- A function computed by a Turing machine within a time bound is computable, provided
that the encoding of the arguments is computable and the encoding of the values has a
computable left inverse. The time bound itself need not be computable. -/
theorem computable_of_computableInTime (h : TM2ComputableInTime ea eb f) (hea : Computable ea)
    {db : List βΓ → β} (hdb : Computable db) (hinv : ∀ b, db (eb b) = b) : Computable f :=
  computable_of_tm2Computable h.toTM2Computable hea hdb hinv

/-- If a machine with an input and an output alphabet outputs the encoding of `f a` on the
encoding of every `a` within `t` steps, for a primitive recursive function `t` of the length
of the encoding, then `f` is primitive recursive, provided that the encoding of the
arguments is primitive recursive and the encoding of the values has a primitive recursive
left inverse. -/
theorem primrec_of_outputsInTime (c : TM2ComputableAux αΓ βΓ) {t : ℕ → ℕ}
    (hout : ∀ a, Nonempty (TM2OutputsInTime c.tm (List.map c.inputAlphabet.invFun (ea a))
      (some (List.map c.outputAlphabet.invFun (eb (f a)))) (t (ea a).length)))
    (ht : Primrec t) (hea : Primrec ea) {db : List βΓ → β} (hdb : Primrec db)
    (hinv : ∀ b, db (eb b) = b) : Primrec f := by
  have hiter : Primrec fun a => (step c.tm)^[t (ea a).length] (start c (ea a)) :=
    (iterate_start_primrec c).comp (hea.pair (ht.comp (Primrec.list_length.comp hea)))
  have hcomp : Primrec fun a =>
      db (result c ((step c.tm)^[t (ea a).length] (start c (ea a)))) :=
    hdb.comp ((result_primrec c).comp hiter)
  exact hcomp.of_eq fun a => by
    obtain ⟨h⟩ := hout a
    rw [result_iterate h.toTM2Outputs (halted_iterate h.toTM2Outputs h.steps_le_m), hinv]

/-- A function computed by a Turing machine within a primitive recursive time bound is
primitive recursive, provided that the encoding of the arguments is primitive recursive
and the encoding of the values has a primitive recursive left inverse. -/
theorem primrec_of_computableInTime (h : TM2ComputableInTime ea eb f) (ht : Primrec h.time)
    (hea : Primrec ea) {db : List βΓ → β} (hdb : Primrec db) (hinv : ∀ b, db (eb b) = b) :
    Primrec f :=
  primrec_of_outputsInTime h.toTM2ComputableAux (fun a => ⟨h.outputsFun a⟩) ht hea hdb hinv

/-- A function computed by a Turing machine in polynomial time is primitive recursive,
provided that the encoding of the arguments is primitive recursive and the encoding of the
values has a primitive recursive left inverse. -/
theorem primrec_of_computableInPolyTime (h : TM2ComputableInPolyTime ea eb f)
    (hea : Primrec ea) {db : List βΓ → β} (hdb : Primrec db) (hinv : ∀ b, db (eb b) = b) :
    Primrec f :=
  primrec_of_outputsInTime h.toTM2ComputableAux (fun a => ⟨h.outputsFun a⟩)
    (polynomial_eval_primrec h.time) hea hdb hinv

end Machines

section PolyTime

/-- A function from words to words that is computable in polynomial time is primitive
recursive, for any codings of the two alphabets by natural numbers. -/
theorem primrec_of_polyTime {Γ Δ : Type} [Primcodable Γ] [Primcodable Δ] {f : List Γ → List Δ}
    (hf : PolyTime f) : Primrec f := by
  obtain ⟨h⟩ := hf
  exact primrec_of_computableInPolyTime h Primrec.id (db := id) Primrec.id fun _ => rfl

/-- A function from words to words that is computable in polynomial time is computable,
for any codings of the two alphabets by natural numbers. -/
theorem computable_of_polyTime {Γ Δ : Type} [Primcodable Γ] [Primcodable Δ]
    {f : List Γ → List Δ} (hf : PolyTime f) : Computable f :=
  (primrec_of_polyTime hf).to_comp

/-- A function from binary words to binary words that is computable in polynomial time is
computable. -/
theorem computable_of_polyTime_word {f : Word → Word} (hf : PolyTime f) : Computable f :=
  computable_of_polyTime hf

/-- Decidability pulls back along polynomial-time reductions, over any alphabets coded by
natural numbers. -/
theorem computablePred_of_reduces' {Γ Δ : Type} [Primcodable Γ] [Primcodable Δ]
    {A : Set (List Γ)} {B : Set (List Δ)} (h : Reduces A B)
    (hB : ComputablePred fun w : List Δ => w ∈ B) :
    ComputablePred fun w : List Γ => w ∈ A := by
  obtain ⟨f, hf, hfA⟩ := h
  obtain ⟨g, hg, hgB⟩ := ComputablePred.computable_iff.1 hB
  refine ComputablePred.computable_iff.2
    ⟨fun w => g (f w), hg.comp (computable_of_polyTime hf), funext fun w => ?_⟩
  rw [hfA w]
  exact congrFun hgB (f w)

/-- Decidability pulls back along polynomial-time reductions: if `A` reduces to `B` in
polynomial time and `B` is decidable, then `A` is decidable. -/
theorem computablePred_of_reduces {A B : Language} (h : Reduces A B)
    (hB : ComputablePred fun w : Word => w ∈ B) : ComputablePred fun w : Word => w ∈ A :=
  computablePred_of_reduces' h hB

/-- The pairing of an input with a guess is primitive recursive. -/
theorem primrec_pair : Primrec₂ pair := by
  have hstep : Primrec₂ fun (_ : Word × Word) (x : Bool × Word) => false :: x.1 :: x.2 :=
    (Primrec.list_cons.comp (Primrec.const false)
      (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.snd.comp Primrec.snd))).to₂
  have hfold : Primrec fun p : Word × Word =>
      p.1.foldr (fun b r => false :: b :: r) (true :: p.2) :=
    Primrec.list_foldr Primrec.fst (Primrec.list_cons.comp (Primrec.const true) Primrec.snd)
      hstep
  refine hfold.of_eq fun p => ?_
  obtain ⟨x, y⟩ := p
  induction x with
  | nil => rfl
  | cons b x ih => simp only [List.foldr_cons, pair, ← ih]

/-- The pairing of an input with a guess is computable. -/
theorem computable_pair : Computable₂ pair :=
  primrec_pair.to_comp

/-- Whether a nondeterministic polynomial-time procedure has, on a given input, a run whose
output passes a decidable test is decidable: the runs are the finitely many strings of
guessed bits of length at most the bound, and the output of each is computable. -/
theorem computablePred_exists_run (T : Procedure) {P : Word → Prop} (hP : ComputablePred P) :
    ComputablePred fun x : Word => ∃ y : Word, T.IsRun x y ∧ P (T.output x y) := by
  obtain ⟨g, hg, rfl⟩ := ComputablePred.computable_iff.1 hP
  have hruns : Computable fun x : Word => wordsUpTo (T.bound.eval x.length) :=
    (wordsUpTo_primrec.comp ((polynomial_eval_primrec T.bound).comp Primrec.list_length)).to_comp
  have htest : Computable₂ fun (x y : Word) => g (T.compute (pair x y)) :=
    hg.comp ((computable_of_polyTime_word T.polyTime).comp computable_pair)
  refine ComputablePred.computable_iff.2
    ⟨fun x => (wordsUpTo (T.bound.eval x.length)).any fun y => g (T.compute (pair x y)),
      list_any_computable hruns htest, funext fun x => ?_⟩
  simp [mem_wordsUpTo, Procedure.IsRun, Procedure.output]

/-- The output of a nondeterministic polynomial-time procedure is a computable function of
the input and the guessed bits. -/
theorem computable_output (T : Procedure) : Computable₂ T.output :=
  ((computable_of_polyTime_word T.polyTime).comp computable_pair).of_eq fun _ => rfl

/-- Whether all runs of a nondeterministic polynomial-time procedure on a given input have
an output that passes a decidable test is decidable. -/
theorem computablePred_forall_run (T : Procedure) {P : Word → Prop} (hP : ComputablePred P) :
    ComputablePred fun x : Word => ∀ y : Word, T.IsRun x y → P (T.output x y) := by
  refine (computablePred_exists_run T hP.not).not.of_eq fun x => ?_
  simp only [not_exists, not_and, not_not]

/-- Every language decidable in polynomial time is decidable. -/
theorem computablePred_of_mem_P {L : Language} (hL : L ∈ P) :
    ComputablePred fun w : Word => w ∈ L := by
  obtain ⟨f, hf, ⟨h⟩⟩ := hL
  have hprim : Primrec f := primrec_of_computableInPolyTime h Primrec.id (db := List.headI)
    Primrec.list_headI fun b => by cases b <;> rfl
  exact ComputablePred.computable_iff.2 ⟨f, hprim.to_comp, funext fun w => propext (hf w).symm⟩

end PolyTime

end Lax238815Proofs.PolyTimeComputable
