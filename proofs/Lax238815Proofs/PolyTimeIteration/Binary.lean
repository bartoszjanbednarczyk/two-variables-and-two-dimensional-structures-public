import Lax238815Proofs.PolyTimeIteration.Pieces

/-!
# Binary numbers

A binary word is read as a number with its least significant bit first (`binValue`); leading
zeros, which stand at the end of the word, are allowed. The module provides:

* the value of a concatenation (`binValue_append`) and the agreement with mathlib's `Nat.bits`
  (`binValue_bits`, `bits_binValue_append_true`);
* the successor (`binSucc`), which maps the bits of a number to the bits of the next one
  (`binSucc_bits`), and is computable in polynomial time (`polyTime_binSucc`);
* the binary notation of the length of a word, that is, the conversion from unary to binary
  (`polyTime_bits_length`, `polyTime_bits_length_comp`), with mathlib's `Nat.bits`.
-/

namespace Lax238815Proofs.PolyTimeIteration

open Polynomial
open Lax238815.PolynomialTime
open Lax238815Proofs.PolyTimeBasics Lax238815Proofs.PolyTimeClosure

variable {Γ : Type}

/-! ### The value of a binary word -/

/-- The number written by a binary word, least significant bit first. -/
def binValue : List Bool → ℕ
  | [] => 0
  | b :: x => b.toNat + 2 * binValue x

/-- The empty word writes zero. -/
@[simp] theorem binValue_nil : binValue [] = 0 :=
  rfl

/-- The number written by a word with a first bit. -/
@[simp] theorem binValue_cons (b : Bool) (x : List Bool) :
    binValue (b :: x) = b.toNat + 2 * binValue x :=
  rfl

/-- The bits of a number, as listed by mathlib, write the number. -/
theorem binValue_bits (n : ℕ) : binValue (Nat.bits n) = n := by
  induction n using Nat.binaryRec' with
  | zero => simp
  | bit b n h ih =>
      rw [Nat.bits_append_bit n b h, binValue_cons, ih, Nat.bit_val]
      omega

/-- The number written by a concatenation: the second word is shifted by the length of the
first. -/
theorem binValue_append (x y : List Bool) :
    binValue (x ++ y) = binValue x + 2 ^ x.length * binValue y := by
  induction x with
  | nil => simp
  | cons b x ih =>
      rw [List.cons_append, binValue_cons, ih, binValue_cons, List.length_cons, pow_succ]
      ring

/-- A word whose last bit is `1` is the list of the bits, as given by mathlib, of the number
it writes. -/
theorem bits_binValue_append_true (x : List Bool) :
    Nat.bits (binValue (x ++ [true])) = x ++ [true] := by
  induction x with
  | nil => simp
  | cons b x ih =>
      have hm : binValue (x ++ [true]) = 0 → b = true := by
        intro h
        rw [h] at ih
        simp at ih
      have hbit : binValue (b :: (x ++ [true])) = Nat.bit b (binValue (x ++ [true])) := by
        rw [binValue_cons, Nat.bit_val]
        omega
      rw [List.cons_append, hbit, Nat.bits_append_bit _ _ hm, ih]

/-! ### The successor -/

/-- The successor of a binary number, least significant bit first. -/
def binSucc : List Bool → List Bool
  | [] => [true]
  | false :: x => true :: x
  | true :: x => false :: binSucc x

/-- The successor writes the next number. -/
@[simp] theorem binValue_binSucc (x : List Bool) : binValue (binSucc x) = binValue x + 1 := by
  induction x with
  | nil => rfl
  | cons b x ih =>
      cases b
      · simp [binSucc]
        omega
      · simp [binSucc, ih]
        omega

/-- The successor is at most one bit longer. -/
theorem length_binSucc_le (x : List Bool) : (binSucc x).length ≤ x.length + 1 := by
  induction x with
  | nil => simp [binSucc]
  | cons b x ih => cases b <;> simp [binSucc, ih]

/-- The successor of the bits of a number, as listed by mathlib, is the list of the bits of
the next number: no leading zero appears. -/
theorem binSucc_bits (n : ℕ) : binSucc (Nat.bits n) = Nat.bits (n + 1) := by
  induction n using Nat.binaryRec' with
  | zero => simp [binSucc]
  | bit b n h ih =>
      rw [Nat.bits_append_bit n b h]
      cases b with
      | false =>
          have hn : Nat.bit false n + 1 = Nat.bit true n := by simp [Nat.bit_val]
          rw [hn, Nat.bits_append_bit n true (fun _ => rfl)]
          rfl
      | true =>
          have hn : Nat.bit true n + 1 = Nat.bit false (n + 1) := by
            simp [Nat.bit_val]
            omega
          rw [hn, Nat.bits_append_bit (n + 1) false (by simp), ← ih]
          rfl

/-- Applying the successor `n` times to the empty word gives the bits of `n`. -/
theorem iterate_binSucc_nil (n : ℕ) : binSucc^[n] [] = Nat.bits n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ih, binSucc_bits]

/-- Applying the successor `n` times makes a word at most `n` bits longer. -/
theorem length_iterate_binSucc_le (n : ℕ) (x : List Bool) :
    (binSucc^[n] x).length ≤ x.length + n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Function.iterate_succ_apply']
      have := length_binSucc_le (binSucc^[n] x)
      omega

/-- The successor on binary numbers is computable in polynomial time. -/
theorem polyTime_binSucc : PolyTime binSucc := by
  refine polyTime_of_eq (polyTime_transduce (σ := Bool) (fun c b => c && b)
    (fun c b => [c != b]) (fun c => if c then [true] else []) true) fun x => ?_
  have h₀ : ∀ x : List Bool, transduce (σ := Bool) (fun c b => c && b) (fun c b => [c != b])
      (fun c => if c then [true] else []) false x = x := by
    intro x
    induction x with
    | nil => rfl
    | cons b x ih => simp [ih]
  induction x with
  | nil => rfl
  | cons b x ih => cases b <;> simp [binSucc, h₀, ih]

/-! ### From unary to binary -/

/-- The binary notation of the length of a word over a finite alphabet is computable in
polynomial time. -/
theorem polyTime_bits_length [Fintype Γ] : PolyTime (fun w : List Γ => Nat.bits w.length) := by
  refine polyTime_of_eq (polyTime_iterate_from polyTime_binSucc (ctr := id) polyTime_id
    (init := fun _ : List Γ => []) (polyTime_const []) (q := X) fun w i hi => ?_)
    fun w => iterate_binSucc_nil _
  have := length_iterate_binSucc_le i []
  simp only [id, List.length_nil, eval_X] at hi this ⊢
  omega

/-- Conversion from unary to binary: the binary notation of the length of the value of a
function computable in polynomial time is computable in polynomial time. -/
theorem polyTime_bits_length_comp {Θ : Type} [Fintype Θ] {f : List Γ → List Θ}
    (hf : PolyTime f) : PolyTime (fun w => Nat.bits (f w).length) :=
  (polyTime_comp hf polyTime_bits_length :)

end Lax238815Proofs.PolyTimeIteration
