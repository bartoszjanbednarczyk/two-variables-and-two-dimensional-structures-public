import Lax238815Proofs.PolyTimeIteration.Fold

/-!
# Values longer than linear: products and polynomial padding

Functions computable in polynomial time whose values are not of linear length: the word
`g w` repeated once for every letter of `c w` (`polyTime_flatMap_const`), all pairs of a
letter of `f w` and a letter of `g w` (`polyTime_product`), and a word of `p(|w|)` copies of a
letter, for every polynomial `p` (`polyTime_replicate_eval`).
-/

namespace Lax238815Proofs.PolyTimeIteration

open Polynomial
open Lax238815.PolynomialTime
open Lax238815Proofs.PolyTimeBasics Lax238815Proofs.PolyTimeClosure

variable {Γ Θ Δ Ω : Type}

/-- Repeating the value of one function once for every letter of the value of another is
computable in polynomial time, if both functions are. The length of the result is the product
of the lengths of the two values. -/
theorem polyTime_flatMap_const [Fintype Θ] [Fintype Δ] {c : List Γ → List Θ} (hc : PolyTime c)
    {g : List Γ → List Δ} (hg : PolyTime g) :
    PolyTime (fun w => (c w).flatMap (fun _ => g w)) :=
  polyTime_flatMap_of_polyTime (h := fun _ x => x) (fun _ => polyTime_id) hc hg

/-- Repeating the value of a function computable in polynomial time once for every letter of
the input is computable in polynomial time. -/
theorem polyTime_flatMap_const_self [Fintype Γ] [Fintype Δ] {g : List Γ → List Δ}
    (hg : PolyTime g) : PolyTime (fun w : List Γ => w.flatMap (fun _ => g w)) :=
  polyTime_flatMap_const polyTime_id hg

/-- The word of all pairs of a letter of the value of one function and a letter of the value
of another, in lexicographic order of the positions, is computable in polynomial time, if
both functions are. -/
theorem polyTime_product [Fintype Δ] [Fintype Ω] {f : List Γ → List Δ} (hf : PolyTime f)
    {g : List Γ → List Ω} (hg : PolyTime g) :
    PolyTime (fun w => (f w).flatMap (fun a => (g w).map (fun b => (a, b)))) :=
  polyTime_flatMap_of_polyTime (h := fun a x => x.map (fun b => (a, b)))
    (fun _ => polyTime_map _) hf hg

/-- The word of all pairs of letters of a word over a finite alphabet is computable in
polynomial time; its length is the square of the length of the word. -/
theorem polyTime_pairs [Fintype Γ] :
    PolyTime (fun w : List Γ => w.flatMap (fun a => w.map (fun b => (a, b)))) :=
  polyTime_product polyTime_id polyTime_id

/-- Replacing every letter of a word by `m` copies of a letter gives as many copies as the
product of the length of the word and `m`. -/
theorem flatMap_replicate (w : List Γ) (m : ℕ) (a : Δ) :
    w.flatMap (fun _ => List.replicate m a) = List.replicate (w.length * m) a := by
  induction w with
  | nil => simp
  | cons x xs ih => rw [List.flatMap_cons, ih, List.length_cons, Nat.succ_mul, Nat.add_comm,
      List.replicate_add]

/-- Polynomial padding in unary: for every polynomial `p`, the word of `p(|w|)` letters over a
one-letter alphabet is computable in polynomial time. -/
theorem polyTime_replicate_eval_unit [Fintype Γ] (p : Polynomial ℕ) :
    PolyTime (fun w : List Γ => List.replicate (p.eval w.length) ()) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      exact polyTime_of_eq (polyTime_append hp hq) fun w => by
        rw [eval_add, List.replicate_add]
  | monomial k c =>
      induction k with
      | zero =>
          exact polyTime_of_eq (polyTime_const (Γ := Γ) (List.replicate c ())) fun w => by simp
      | succ k ih =>
          refine polyTime_of_eq (polyTime_flatMap_const_self ih) fun w => ?_
          rw [flatMap_replicate]
          congr 1
          simp only [eval_monomial]
          ring

/-- Polynomial padding: for every polynomial `p` and every letter `a`, the word of `p(|w|)`
copies of `a` is computable in polynomial time. -/
theorem polyTime_replicate_eval [Fintype Γ] (p : Polynomial ℕ) (a : Δ) :
    PolyTime (fun w : List Γ => List.replicate (p.eval w.length) a) :=
  polyTime_of_eq (polyTime_comp (polyTime_replicate_eval_unit p) (polyTime_map fun _ => a))
    fun w => by simp

/-- Polynomial padding of the value of a function: for every polynomial `p` and every letter
`a`, the word of `p(|f w|)` copies of `a` is computable in polynomial time, if `f` is. -/
theorem polyTime_replicate_eval_comp [Fintype Θ] {f : List Γ → List Θ} (hf : PolyTime f)
    (p : Polynomial ℕ) (a : Δ) :
    PolyTime (fun w => List.replicate (p.eval (f w).length) a) :=
  (polyTime_comp hf (polyTime_replicate_eval p a) :)

/-- Appending `p(|w|)` copies of a letter to a word over a finite alphabet is computable in
polynomial time, for every polynomial `p`. -/
theorem polyTime_append_replicate_eval [Fintype Γ] (p : Polynomial ℕ) (a : Γ) :
    PolyTime (fun w : List Γ => w ++ List.replicate (p.eval w.length) a) :=
  polyTime_append polyTime_id (polyTime_replicate_eval p a)

end Lax238815Proofs.PolyTimeIteration
