import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Computability.Halting

/-!
# Tools for bounded search over binary words

The value of a fixed polynomial with natural coefficients is a primitive recursive function
of its argument; the list of all binary words of length at most `n` is a primitive recursive
function of `n`; and whether some member of a computable list satisfies a computable test is
computable.
-/

namespace Lax238815Proofs.Computable.BoundedSearch

/-- The value of a fixed polynomial with natural coefficients is a primitive recursive
function of the argument. -/
theorem polynomial_eval_primrec (p : Polynomial ℕ) : Primrec fun n : ℕ => p.eval n := by
  induction p using Polynomial.induction_on with
  | C a => simpa using Primrec.const a
  | add p q hp hq => simpa using Primrec.nat_add.comp hp hq
  | monomial n a h =>
    exact (Primrec.nat_mul.comp h Primrec.id).of_eq fun x => by simp [pow_succ, mul_assoc]

/-- The list of all binary words of length at most `n`. -/
def wordsUpTo : ℕ → List (List Bool)
  | 0 => [[]]
  | n + 1 => [] :: (wordsUpTo n).flatMap fun w => [true :: w, false :: w]

/-- A binary word is in the list of words of length at most `n` exactly if its length is at
most `n`. -/
theorem mem_wordsUpTo {n : ℕ} {w : List Bool} : w ∈ wordsUpTo n ↔ w.length ≤ n := by
  induction n generalizing w with
  | zero => simp [wordsUpTo]
  | succ n ih =>
    cases w with
    | nil => simp [wordsUpTo]
    | cons b w => cases b <;> simp [wordsUpTo, ih]

/-- The list of all binary words of length at most `n` is a primitive recursive function
of `n`. -/
theorem wordsUpTo_primrec : Primrec wordsUpTo := by
  have hext : Primrec₂ fun (_ : ℕ × List (List Bool)) (w : List Bool) =>
      [true :: w, false :: w] :=
    (Primrec.list_cons.comp (Primrec.list_cons.comp (Primrec.const true) Primrec.snd)
      (Primrec.list_cons.comp (Primrec.list_cons.comp (Primrec.const false) Primrec.snd)
        (Primrec.const []))).to₂
  have hstep : Primrec₂ fun (_ : ℕ) (L : List (List Bool)) =>
      [] :: L.flatMap fun w => [true :: w, false :: w] :=
    (Primrec.list_cons.comp (Primrec.const []) (Primrec.list_flatMap Primrec.snd hext)).to₂
  refine (Primrec.nat_rec₁ [[]] hstep).of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih => simp only [wordsUpTo, ← ih]

/-- Whether some member of a computable list passes a computable test is computable. -/
theorem list_any_computable {α β : Type} [Primcodable α] [Primcodable β] {l : α → List β}
    {p : α → β → Bool} (hl : Computable l) (hp : Computable₂ p) :
    Computable fun a => (l a).any (p a) := by
  have htest : Computable₂ fun (x : α × ℕ × Bool) (b : β) => p x.1 b :=
    hp.comp (Computable.fst.comp Computable.fst) Computable.snd
  have hstep : Computable₂ fun (a : α) (x : ℕ × Bool) =>
      x.2 || ((l a)[x.1]?.map (p a)).getD false :=
    Primrec.or.to_comp.comp (Computable.snd.comp Computable.snd)
      (Computable.option_getD
        (Computable.option_map
          (Computable.list_getElem?.comp (hl.comp Computable.fst)
            (Computable.fst.comp Computable.snd)) htest)
        (Computable.const false))
  have hrec := Computable.nat_rec (Computable.list_length.comp hl) (Computable.const false) hstep
  refine hrec.of_eq fun a => ?_
  have key : ∀ n : ℕ, Nat.rec (motive := fun _ => Bool) false
      (fun i r => r || ((l a)[i]?.map (p a)).getD false) n = ((l a).take n).any (p a) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.take_add_one, List.any_append, ← ih]
      rcases h : (l a)[n]? with _ | b <;> simp [h]
  rw [key, List.take_length]

end Lax238815Proofs.Computable.BoundedSearch
